# 証明と公開 API の検査

## 手元での確認

`python3 scripts/verify.py --quick` は、import の境界、[基本操作](../Foundation/Examples/Start.lean)、[プログラムの出力例](../Foundation/Examples/Trace.lean)、README の Lean コードを検査します。初回は `--fetch-cache` を追加できます。このときは入門例から import をたどり、必要な mathlib モジュールとその依存分だけを要求します。結果は `.lake/quick/status.json` に保存され、全体の監査結果と区別できます。

macOS の `--fetch-cache` は、固定した mathlib の `Cache.Main` を Lean で直接実行します。これにより、macOS の最低対応バージョンが異なる静的ライブラリをリンクせずに済みます。Linux では `lake exe cache get` を使います。どちらも同じモジュールを取得します。

## ライブラリ全体の検証

```sh
LEAN_NUM_THREADS=1 nix develop --no-update-lock-file .#default -c python3 scripts/verify.py --fetch-cache
```

この例は 1 スレッドで実行します。キャッシュ取得済みの環境では `--fetch-cache` を省けます。[検査スクリプト](../scripts/verify.py) は Lean と Lake が使う Lean の版、固定ファイルのハッシュ、パッケージのリビジョンと作業ツリーを確認します。検査中に依存先の版を更新しません。[CI](../.github/workflows/lean.yml) は PR と `main` への push ごとに実行します。GitHub ホストの一時 Linux VM では [Nix をシングルユーザーで導入](https://github.com/cachix/install-nix-action#install-nix-in-single-user-mode)し、ビルド専用のシステムユーザーを作成しません。空き容量の少ない GitHub ホストの一時 VM でのみ、未使用の SDK を片付けます。

簡易検査と全体検査はどちらも `lake --wfail build` を使います。初回のビルドでも、キャッシュからメッセージを再表示したときでも、警告があれば検査は失敗します。`#check` や `#eval` の情報出力は許可します。

型の階層に関する `linter.checkUnivs` には、一部の構造体だけに適用する例外があります。たとえば [`Presentation`](../Foundation/Logic/Presentation.lean) は、判断と規則をそれぞれ独立した宇宙に置けます。構造体全体の型には両者の最大値が現れますが、各フィールドではこの区別が必要です。例外は `set_option … in` で該当の宣言だけに限定しています。

全体検査は次の順に進みます。

1. [失敗例のテスト](../scripts/test_audit.py) で、未完成の証明、未定義の対象、追加公理、重複、対象名の取り違え、不完全な出力などを確実に検出できるか確認します。
2. Lean のパーサで import を読み、[標準入口](../Foundation.lean) と [全機能](../Foundation/All.lean)、[使用例](../Foundation/Examples.lean) の依存関係を検査します。すべてのライブラリモジュールが全機能から、すべての例が使用例の入口から到達可能であることを個別に確認します。たとえば `Foundation.Symmetric` の下で公開する方式は、`Foundation.All` が別の経路から読み込んでいても `Foundation.Symmetric` 単体で到達できる必要があります。[各層の依存規則](architecture.md) も検査します。標準入口をビルドしたら、[README](../README.md) の各 `lean` コードブロックを個別のファイルとして保存し、警告もエラーとしてコンパイルします。[追加ビルド対象](additional-build-targets.txt) のビルドでは各モジュールの実行例や `#guard` も検査します。
3. [監査対象一覧](axiom-audit-targets.txt) の各宣言を [監査スクリプト](../scripts/audit_axioms.py) で照合します。対象は ROM の既存検査、圏論的な安全性論理、PRG、Encrypt-then-MAC、ElGamal、適応的な置換、終端、符号化、有限打切り、サービスと MAC の実行証明です。追加時は一覧と該当する `docs/*-axioms.lean` の両方を更新します。検査ファイルにはライブラリの import、`#print axioms`、空行と `--` のコメント行だけを置きます。
4. Lean の終了状態、対象名、重複、欠落、出力形式と推移的な公理依存を照合します。許可する公理は `propext`、`Classical.choice`、`Quot.sound` の3つです。公理を使わない宣言も受理し、`sorryAx` や許可外の公理は拒否します。
5. 公開入口と追加対象を一緒に読み込み、全モジュールの宣言を `Lean.collectAxioms` で検査します。非公開の補題や自動生成された宣言も同じ基準で検査し、読み込んだモジュール名がソースの一覧と一致するか確かめます。

直近の結果は `.lake/verification/status.json` にあります。`run` が示すサブディレクトリにコミット、固定ファイルのハッシュ、環境、検査対象、コマンドごとの終了状態、Lean の出力と `audit.json` を保存します。CI のログは Actions の成果物から取得できます。

一覧の監査は指定した定理の削除や改名を検出します。全体の監査は一覧にない新しい宣言も検査します。`audit.json` の `files` に指定した宣言ごとの依存、`modules` に全モジュールの集計が残ります。定理の引数にある暗号学的な仮定、攻撃者クラス、観測や資源モデルの妥当性は別に吟味してください。[Lean の証明検査](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) と [公理の説明](https://lean-lang.org/doc/reference/latest/Axioms/) に、型検査と公理依存の意味が記載されています。


## CI のビルドキャッシュ

[ワークフロー](../.github/workflows/lean.yml) はツールチェーンと mathlib のアーカイブに加え、検証済みの `main` のビルド出力を保存します。PR はこれを読み込みます。完全に一致するキャッシュがないときは、同じ OS、CPU アーキテクチャ、ツールチェーンと依存関係で作成した既存のキャッシュを探します。[GitHub Actions のキャッシュの照合規則](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching#cache-key-matching) に従います。

キャッシュには `.lake/build/lib/lean` と、`.lake/build/ir` の C・ビットコードとハッシュを含めます。コンパイラを起動するための一時ファイル `*.setup.json` や以前の監査結果は含めません。キャッシュの有無にかかわらず Lake にビルドを依頼し、変更したモジュールと、その変更に依存するモジュールを再ビルドします。import の検査、失敗例のテスト、README のコンパイル、指定宣言と全モジュールの公理監査は毎回実行します。

GitHub Actions の実行概要には、キャッシュの状態と検査ごとの所要秒数が表示されます。`exact` は同一のソース、`partial` は同一の依存関係で異なるソース、`cold` はキャッシュが見つからなかったことを表します。

初回やキャッシュが失効した場合は、通常のビルドで再作成します。キャッシュ形式を変えるときは、ワークフローの保存キーと復元キーの `foundation-v1-` を一緒に更新します。
