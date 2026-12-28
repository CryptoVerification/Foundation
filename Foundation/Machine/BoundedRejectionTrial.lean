module

public import Foundation.Machine.BoundedRejectionCounter

/-!
# A single trial of bounded rejection sampling

A seven-transition step draws one fresh fair bit and updates the
little-endian comparison. On a rejected trial the machine erases exactly
the bits just written while leaving the spent-token prefix unchanged.
-/

@[expose] public section

namespace Machine.BoundedRejectionSampling
open Foundation.Probability

set_option maxRecDepth 6000

private def address : Ordering → Nat
  | .eq => 24
  | .lt => 29
  | .gt => 34

private def cells (before after : List (Option Bool)) : Tape :=
  match after with
  | [] => { left := before }
  | b :: tail => { left := before, current := b, right := tail }

private def scan (prior : Ordering) (before : List (Option Bool))
    (remaining : List Bool) (written old : List (Option Bool)) : Configuration :=
  { pc := address prior
    inputTape := cells before (suffix remaining)
    outputTape := cells written old }

private def sampled (c : Configuration) (bit : Bool) : Configuration :=
  { c with pc := c.pc + 2, outputTape := c.outputTape.write (some bit) }

private theorem draw (prior : Ordering) (before written old : List (Option Bool))
    (b : Bool) (rest : List Bool) :
    let c := scan prior before (b::rest) written old
    evalConfigWithin program c 2 = sampleBit.map (sampled c) := by
  intro c
  have h : trace 1 c = some { c with pc := c.pc + 1 } := by
    cases prior <;> cases b <;> rfl
  rw [evalConfigWithin, checked h, PMF.pure_bind]
  have hr : next program { c with pc := c.pc + 1 } =
      some (.inr (sampled c false, sampled c true)) := by cases prior <;> rfl
  simp only [stepPMF, hr]
  congr 1
  funext bit
  cases bit <;> rfl

set_option maxHeartbeats 1000000 in
private theorem scan_bit (prior : Ordering) (before written old : List (Option Bool))
    (b : Bool) (rest : List Bool) :
    evalConfigWithin program (scan prior before (b::rest) written old) 7 =
      sampleBit.map (fun bit => scan (BinaryComparison.update prior bit b)
        (some b :: before) rest (some bit :: written) old.tail) := by
  rw [show 7 = 2 + 5 by rfl, evalConfigWithin_add, draw, PMF.bind_map, ← PMF.bind_pure_comp]
  congr 1
  funext bit
  apply checked
  cases prior <;> cases b <;> cases bit <;> cases old <;> rfl

private theorem scan_all (modulus : List Bool) (prior : Ordering)
    (before written old : List (Option Bool)) :
    evalConfigWithin program (scan prior before modulus written old)
        (7 * modulus.length) =
      (uniform (Fin modulus.length → Bool)).map (fun bits =>
        scan (BinaryComparison.compare prior ((List.ofFn bits).zip modulus))
          (modulus.reverse.map some ++ before) []
          ((List.ofFn bits).reverse.map some ++ written) (old.drop modulus.length)) := by
  induction modulus generalizing prior before written old with
  | nil => simp [evalConfigWithin, BinaryComparison.compare, PMF.map_const, Function.const_def]
  | cons b rest ih =>
    rw [show 7 * (b :: rest).length = 7 + 7 * rest.length by simp; omega,
      evalConfigWithin_add, scan_bit, PMF.bind_map]
    simp only [Function.comp_def, ih, List.length_cons]
    rw [← uniform_bits_cons, PMF.map_bind]
    congr 1
    funext bit
    simp only [PMF.map_comp, Function.comp_def, List.ofFn_cons, List.zip_cons_cons,
      BinaryComparison.compare, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.singleton_append, List.append_assoc]
    congr 1
    funext bits
    congr 1
    simp [List.drop_tail]

def finish (s r : Nat) (bits sample : List Bool) : Configuration :=
  { pc := if Binary.value sample < Binary.value bits then 29
      else if Binary.value bits < Binary.value sample then 34 else 24
    inputTape := { left := bits.reverse.map some ++ none :: (marks s ++ tokens r) }
    outputTape := { left := sample.reverse.map some } }

theorem draw_candidate (s r : Nat) (bits : List Bool) (old : Nat)
    (hw : 2 ≤ bits.length) (ho : old ≤ bits.length) :
    evalConfigWithin program (ready s r bits old) (5 + 7 * bits.length) =
      (uniform (Fin bits.length → Bool)).map
        (fun b => finish s r bits (List.ofFn b)) := by
  have h : trace 5 (ready s r bits old) =
      some (scan .eq (none :: (marks s ++ tokens r)) bits []
        (none :: List.replicate old none)) := by
    match bits with
    | [] | [_] => simp at hw
    | _::b::_ => cases b <;> rfl
  rw [evalConfigWithin_add, checked h, PMF.pure_bind, scan_all]
  congr 1
  funext b
  have hFirst := List.map_fst_zip (l₁ := List.ofFn b) (l₂ := bits) (by simp)
  have hSecond := List.map_snd_zip (l₁ := List.ofFn b) (l₂ := bits) (by simp)
  have hd : cells ((List.ofFn b).reverse.map some)
      ((none :: List.replicate old none).drop bits.length) =
      { left := (List.ofFn b).reverse.map some } := by
    rw [← List.replicate_succ, List.drop_replicate]
    have small : old + 1 - bits.length ≤ 1 := by omega
    generalize old + 1 - bits.length = d at small ⊢
    interval_cases d <;> rfl
  simp only [BinaryComparison.compare_values, hFirst, hSecond, scan, List.append_nil,
    hd, finish]
  split_ifs <;> rfl

end Machine.BoundedRejectionSampling
