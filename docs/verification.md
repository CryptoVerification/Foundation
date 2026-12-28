# 証明と公開 API の検査

## 手元での確認

[Nix の開発環境](../flake.nix) には固定した Lean と、TOML を標準で読める Python が入っています。スクリプトを直接実行する場合は Python 3.11 以降を使います。

| [Lake](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) のコマンド | 検査範囲 |
|---|---|
| `lake --wfail build` | 標準入口とその依存先 |
| `lake --wfail test` | [テスト用ライブラリのルート](../lakefile.toml) とその依存先 |
| `lake --wfail lint` | 標準入口の lint |
| `lake --wfail lint --linters=.missingDocs Foundation` | 標準入口とその依存先の公開定義やフィールドに付ける説明 |
| `lake --wfail lint Foundation.All Foundation.Examples` | ライブラリと実行例全体の lint |

Lean のソースを検査する lint はビルド時に走ります。`lake lint` の最後に `No environment linters were run` と出るのは、ビルド後の環境を調べる追加の lint が登録されていない場合です。`--linters` で検査項目を変えると対象のモジュールが再ビルドされるため、説明の検査は手元で個別に実行できます。

`python3 scripts/verify.py --quick` は、import の境界、[基本操作](../Foundation/Examples/Start.lean)、[プログラムの出力例](../Foundation/Examples/Trace.lean)、README の Lean コードを検査します。初回は `--fetch-cache` を追加できます。このときは入門例から import をたどり、必要な mathlib モジュールとその依存分だけを要求します。結果は `.lake/quick/status.json` に保存され、全体の監査結果と区別できます。

macOS の `--fetch-cache` は、固定した mathlib の `Cache.Main` を Lean で直接実行します。これにより、macOS の最低対応バージョンが異なる静的ライブラリをリンクせずに済みます。Linux では `lake exe cache get` を使います。簡易検査では入門例から、全体検査では `Foundation.All` と `Foundation.Examples` から、非公開の import も含めて依存先をたどります。どちらの OS でも、そこで見つかった mathlib のモジュールと依存先だけを取得します。対象は各検査のログの `coverage.log` で確認できます。

## ライブラリ全体の検証

```sh
LEAN_NUM_THREADS=1 nix develop --no-update-lock-file .#default -c python3 scripts/verify.py --fetch-cache
```

この例は 1 スレッドで実行します。キャッシュ取得済みの環境では `--fetch-cache` を省けます。[検査スクリプト](../scripts/verify.py) は Lean と Lake が使う Lean の版、固定ファイルのハッシュ、パッケージのリビジョンと作業ツリーを確認します。検査中に依存先の版を更新しません。[CI](../.github/workflows/lean.yml) は PR と `main` への push ごとに実行します。GitHub が提供する一時的な Linux VM では、Nix デーモンのビルド用ユーザーにシステム用の UID を割り当てます。未使用の SDK を削除して空き容量を確保する処理も、残りの容量が少ない一時 VM に限っています。

簡易検査と全体検査はどちらも Lake の `--wfail` を使います。初回のビルドでも、キャッシュからメッセージを再表示したときでも、警告があれば検査は失敗します。`#check` や `#eval` の情報出力は許可します。

有限の計算を証明に使うときは `decide` や `decide +kernel` で検査します。mathlib の `linter.style.nativeDecide` を使えるファイルでは、`native_decide` による追加の公理依存をビルド時にも指摘します。全体検査ではこの lint と独立に、Lean が報告する各宣言の公理依存を照合します。

型の階層に関する `linter.checkUnivs` には、一部の構造体だけに適用する例外があります。たとえば [`Presentation`](../Foundation/Logic/Presentation.lean) は、判断と規則をそれぞれ独立した宇宙に置けます。構造体全体の型には両者の最大値が現れますが、各フィールドではこの区別が必要です。例外は `set_option … in` で該当の宣言だけに限定しています。

全体検査は次の順に進みます。

1. [失敗例のテスト](../scripts/test_audit.py) で、未完成の証明、未定義の対象、追加公理、重複、対象名の取り違え、不完全な出力などを確実に検出できるか確認します。
2. Lean のパーサで `module` 宣言と各 import の公開範囲を読み、[標準入口](../Foundation.lean) と [全機能](../Foundation/All.lean)、[使用例](../Foundation/Examples.lean) の依存関係を検査します。ライブラリは `public import` だけをたどって全機能から到達できることを確認します。使用例の網羅性と[各層の依存規則](architecture.md)は非公開の import も含めて検査します。たとえば `Foundation.Symmetric` の下で公開する方式は、`Foundation.All` が別の経路から読み込んでいても `Foundation.Symmetric` 単体で到達できる必要があります。標準入口をビルドしたら、[README](../README.md) の各 `lean` コードブロックを個別のファイルとして保存し、警告もエラーとしてコンパイルします。`lake test` で実行例や `#guard` も検査し、同じルートに `lake lint` を実行します。
3. [監査対象一覧](axiom-audit-targets.txt) の各宣言を [監査スクリプト](../scripts/audit_axioms.py) で照合します。対象は [ポリグラフの書き換えと実行例](polygraph-axioms.lean)、ROM の既存検査、圏論的な安全性論理、PRG、Encrypt-then-MAC、ElGamal、適応的な置換、終端、符号化、有限打切り、サービスと MAC の実行証明です。追加時は一覧と該当する `docs/*-axioms.lean` の両方を更新します。検査ファイルは `module` で始め、ライブラリの `import`、`#print axioms`、空行と `--` のコメント行だけを置きます。
4. Lean の終了状態、対象名、重複、欠落、出力形式と推移的な公理依存を照合します。許可する公理は `propext`、`Classical.choice`、`Quot.sound` の3つです。公理を使わない宣言も受理し、`sorryAx` や許可外の公理は拒否します。
5. 全ソースの一覧から監査専用の `all-modules.lean` を生成します。各モジュールを個別に `import all` で読み込み、宣言ごとに公理依存を `Lean.collectAxioms` で検査します。非公開の補題や自動生成された宣言も同じ基準で検査し、読み込んだモジュール名がソースの一覧と一致するか確かめます。

直近の結果は `.lake/verification/status.json` にあります。`run` が示すサブディレクトリにコミット、固定ファイルのハッシュ、環境、検査対象、コマンドごとの終了状態、Lean の出力と `audit.json` を保存します。CI のログは Actions の成果物から取得できます。

ポリグラフの監査は、例のビルドと分けて実行します。過去の実験記録にある `PolygraphAudit.lean` の検査対象も上記の監査に含まれます。複数の分野で使う宣言はどれか一つの検査ファイルに登録します。ビルド済みの作業ツリーで、全ファイルの公理依存だけを再検査するには `python3 scripts/audit_axioms.py` を実行します。

一覧の監査は指定した定理の削除や改名を検出します。全体の監査は一覧にない新しい宣言も検査します。`audit.json` の `files` に指定した宣言ごとの依存、`modules` に全モジュールの集計が残ります。定理の引数にある暗号学的な仮定、攻撃者クラス、観測や資源モデルの妥当性は別に吟味してください。[Lean の証明検査](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) と [公理の説明](https://lean-lang.org/doc/reference/latest/Axioms/) に、型検査と公理依存の意味が記載されています。

## 個別の Lean 実験を再検証する

[実験の検査処理](experiments/lean_support.py) を使うスクリプトは、対象モジュールを
`lake --wfail build` でビルドし、全体検査と同じ公理監査を指定した宣言に適用します。
たとえば、次のコマンドで証明ごとの公理依存と、検査に使ったファイルの SHA-256 を
JSON で標準出力に書き出せます。

```sh
python3 docs/experiments/classical-bit-encryption-lean-repair.py
```

入力には、Lean のパーサでたどったローカルの依存ファイル、ツールチェーンと依存の
固定に使うファイル、検査スクリプトを含めます。パスはリポジトリのルートからの相対パスです。
検査中に入力が変わると失敗します。

[8ビットの比較実験](experiments/classical-bit-encryption-lean-eight-bit-certified-comparison.py)
のように別の検査結果を使う場合は、その検査も現在のソースで実行し、
結果を `.lake/experiments/` に保存します。複数の結果が同じファイルを参照するときは、
そのハッシュの一致を確認します。`docs/experiments/` にある過去の JSON は元の実験記録として保持します。

## CI のビルドキャッシュ

[ワークフロー](../.github/workflows/lean.yml) はツールチェーンと mathlib のアーカイブに加え、検証済みの `main` のビルド出力を保存します。PR はこれを読み込みます。完全に一致するキャッシュがないときは、同じ OS、CPU アーキテクチャ、ツールチェーンと依存関係で作成した既存のキャッシュを探します。[GitHub Actions のキャッシュの照合規則](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching#cache-key-matching) に従います。

キャッシュには `.lake/build/lib/lean` と、`.lake/build/ir` の C・ビットコードとハッシュを含めます。コンパイラを起動するための一時ファイル `*.setup.json` や以前の監査結果は含めません。キャッシュの有無にかかわらず Lake にビルドを依頼し、変更したモジュールと、その変更に依存するモジュールを再ビルドします。import の検査、失敗例のテスト、README のコンパイル、指定宣言と全モジュールの公理監査は毎回実行します。

Lean と mathlib のアーカイブは OS、CPU アーキテクチャ、`lean-toolchain` と
`lake-manifest.json` で区別します。テストや lint の設定だけを変更したときも再利用できます。
Foundation のビルド出力には `lakefile.toml` と Nix 環境の設定も含めて照合します。

GitHub Actions の実行概要には、2種類のキャッシュの状態、検査ごとの所要秒数、
ルートファイルを含むモジュール数、公理監査を通った宣言数が表示されます。`exact` は同一のソース、`partial` は同一の依存関係で異なるソース、`cold` はキャッシュが見つからなかったことを表します。

初回やキャッシュが失効した場合は、通常のビルドで再作成します。キャッシュ形式を変えるときは、ワークフローの保存キーと復元キーの `foundation-v1-` を一緒に更新します。
