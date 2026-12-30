module

public import Foundation.SQIsign.Reduction.Phase
public import Foundation.CHK.PPT.Wiring

/-!
# Map a one-hint simulator over a transcript bank

The input stack holds hints in reverse order. One transition pops a hint,
calls the simulator with the same key and pushes one transcript.
-/

@[expose] public section

namespace SQIsign.Reduction

open CHK.PPT Foundation.Probability FiatShamir
open scoped ENNReal
noncomputable section

variable {X Y : Type} {n : Nat} {ε : ℝ≥0∞}

theorem Run.mono {p : Code} {x : Cell} {e : X → Cell} {μ : PMF X} {δ : ℝ≥0∞}
    (h : Run n p x e μ δ) (le : δ ≤ ε) : Run n p x e μ ε := by
  obtain ⟨a, ha, he⟩ := h
  exact ⟨a, ha, fun D hd => (he D hd).trans le⟩

private theorem wire_time (w : Wire) : w.cost = w.code.time n := by
  induction w <;> simp_all [Wire.cost, Wire.code, Code.time]

private theorem fixed {x : Cell} {e : X → Cell} {y : X}
    (w : Wire) (h : w.read x = e y) : Run n w.code x e (PMF.pure y) ε := by
  apply Run.mono (δ := 0) _ zero_le
  apply Run.exact
  rw [PMF.pure_map, ← h, ← wire_time]
  exact w.runs _ _ _

private theorem feed {x : Cell} {e : X → Cell} {μ : PMF X} {p : Code} (w : Wire)
    (h : Run n p (w.read x) e μ ε) : Run n (.feed w p) x e μ ε := by
  obtain ⟨a, ha, he⟩ := h
  exact ⟨a, Runs.feed ha (by rw [Code.feed, Code.time, wire_time]), he⟩

private theorem branch {x : Cell} {e : X → Cell} {μ : PMF X} {p q : Code} (w : Wire)
    (h : Run n (if (w.read x).test then p else q) x e μ ε) :
    Run n (.branch w.code p q) x e μ ε := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨a, Runs.branch (w.runs _ _ _) ha ?_, he⟩
  rw [Code.time, wire_time (n := n)]
  dsimp only
  split <;> omega

/-- A stack has a unique empty tag, even when the top cell is empty. -/
def stack (e : X → Cell) : List X → Cell
  | [] => .nil
  | x :: xs => .pair (e x) (stack e xs)

namespace Bank

/-- Compile initialization, one pop/simulate/push transition and finalization. -/
def phase (single : Code) : Phase :=
  let key := Wire.l (.l .root)
  let rest := Wire.r (.l .root)
  let acc := Wire.r .root
  let arg := Wire.pair key (.l rest)
  { start := (Wire.pair .root .zero).code
    step := .branch rest.code
      (.pair (Wire.pair key (.r rest)).code (.pair (.feed arg single) acc.code)) .input
    finish := (Wire.pair key acc).code }

/-- One ideal transition at a fixed public key. -/
def step (f : X → PMF Y) : List X × List Y → PMF (List X × List Y)
  | ([], a) => PMF.pure ([], a)
  | (x :: xs, a) => (f x).map fun y => (xs, y :: a)

variable {S : FiatShamir.Sigma} {H : Type}

/-- Law of the finished stack from a given intermediate state. -/
def remaining (sim : S.Simulator H) (x : S.Statement) (s : List H × List S.Transcript) :=
  (S.simulateList sim x s.1.reverse).map fun ts => ts ++ s.2

private theorem append (sim : S.Simulator H) (x : S.Statement) (hs : List H) (h : H) :
    S.simulateList sim x (hs ++ [h]) = (sim x h).bind fun t =>
      (S.simulateList sim x hs).map fun ts => ts ++ [t] := by
  induction hs with
  | nil => simp [FiatShamir.Sigma.simulateList, PMF.pure_map]
  | cons a hs ih =>
    simp only [List.cons_append, FiatShamir.Sigma.simulateList, ih, PMF.bind_bind,
      PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.pure_map]
    rw [PMF.bind_comm (sim x a)]

theorem stable (sim : S.Simulator H) (x : S.Statement) (s : List H × List S.Transcript) :
    (step (sim x) s).bind (remaining sim x) = remaining sim x s := by
  rcases s with ⟨_ | ⟨h, hs⟩, a⟩
  · simp [step]
  · simp [step, remaining, append, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      Function.comp_def]

/-- Input, pending hints and accumulated transcripts are retained by references. -/
def state (key : Cell) (hint : H → Cell) (tr : X → Cell) (s : List H × List X) : Cell :=
  .pair (.pair key (stack hint s.1)) (stack tr s.2)

theorem advance (key : Cell) (hint : H → Cell) (tr : X → Cell)
    (single : Code) (f : H → PMF X)
    (ok : ∀ h, Run n single (.pair key (hint h)) tr (f h) ε) (s : List H × List X) :
    Run n (phase single).step (state key hint tr s) (state key hint tr) (step f s) ε := by
  unfold phase
  apply branch
  rcases s with ⟨_ | ⟨h, hs⟩, a⟩
  · exact fixed .root rfl
  · let keyW := Wire.l (.l .root)
    let rest := Wire.r (.l .root)
    let acc := Wire.r .root
    let z := state key hint tr (h :: hs, a)
    have left : Run n (Wire.pair keyW (.r rest)).code z
        (fun _ : Unit => .pair key (stack hint hs)) (PMF.pure ()) 0 := fixed _ rfl
    have right : Run n acc.code z (fun _ : Unit => stack tr a) (PMF.pure ()) 0 := fixed _ rfl
    have call : Run n (.feed (.pair keyW (.l rest)) single) z tr (f h) ε :=
      feed _ (ok h)
    have r := (left.pair (call.pair right)).map (d := state key hint tr)
      (fun u => (hs, u.2.1 :: a)) (fun _ => rfl)
    simp only [PMF.pure_bind, PMF.pure_map,
      zero_add, add_zero, PMF.map_bind] at r
    exact r

/-- The complete bank is generated from a simulator for a single hint. -/
theorem run (p single : Code) (sim : S.Simulator H) (x : S.Statement)
    (key : Cell) (hint : H → Cell) (tr : S.Transcript → Cell)
    (hs : List H) (length : hs.length = p.time n)
    (ok : ∀ h, Run n single (.pair key (hint h)) tr (sim x h) ε) :
    Run n ((phase single).compile p) (.pair key (stack hint hs.reverse))
      (fun ts => .pair key (stack tr ts)) (S.simulateList sim x hs) (cost (p.time n) ε) := by
  let spec : (phase single).Spec p n (fun _ : Unit => .pair key (stack hint hs.reverse))
      (fun ts => .pair key (stack tr ts)) (fun _ => S.simulateList sim x hs) ε := {
    State := List H × List S.Transcript
    encode := state key hint tr
    init := fun _ => (hs.reverse, [])
    move := step (sim x)
    read := Prod.snd
    residual := remaining sim x
    rank := fun s => s.1.length
    initial := by intro u; simp [remaining]; exact PMF.map_id _
    fits := by simp [length]
    decreases := by
      rintro ⟨_ | ⟨h, rest⟩, a⟩ t ht
      · rw [step, PMF.mem_support_pure_iff] at ht
        simp [ht]
      · rw [step, PMF.mem_support_map_iff] at ht
        obtain ⟨z, _, rfl⟩ := ht
        simp
    stable := stable sim x
    terminal := by
      rintro ⟨_ | ⟨h, rest⟩, a⟩ h0 <;>
        simp_all [remaining, FiatShamir.Sigma.simulateList, PMF.pure_map]
    enter := fun _ => fixed (.pair .root .zero) rfl
    advance := advance key hint tr single _ ok
    leave := fun s => fixed (.pair (.l (.l .root)) (.r .root)) rfl }
  exact spec.run ()

end Bank
end
end SQIsign.Reduction
