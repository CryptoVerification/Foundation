module

public import Foundation.UC

/-!
# Using statistical realization

The outer protocol chooses the second message from the first delivery. A single adversary
may inspect both passive wires. The final example checks that changing an honest output
cannot be hidden by any simulator.
-/

@[expose] public section

namespace UCExamples

open UC UC.Channel Foundation Foundation.Probability CategoryTheory
open scoped ENNReal

/-- Relay a message to a second channel after applying a local transformation. -/
noncomputable def relay {n m : Nat} (f : Bits n → Bits m) :
    Converter (messages n ⊞ messages m) ⟨Bits n, fun _ => Bits m⟩ where
  State := Unit
  init := PMF.pure ()
  act x _ := .ask (.inl x) fun y => .ask (.inr (f y)) fun z => .done (z, ())

/-- The two network ports are controlled jointly, with no restriction on scheduling. -/
theorem relay_secure {n m : Nat} (f : Bits n → Bits m) :
    Realizes (((real n).par (real m)).wrap (relay f))
      (((ideal n).par (ideal m)).wrap (relay f)) 0 := by
  simpa only [zero_add] using ((secure n).par (secure m)).wrap (relay f)

/-- A concrete simulator for the same outer protocol, before composing with the attacker. -/
theorem relay_simulator {n m : Nat} (f : Bits n → Bits m) :
    Simulates (((real n).par (real m)).wrap (relay f))
      (((ideal n).par (ideal m)).wrap (relay f)) ((simulator n).par (simulator m)) 0 := by
  simpa only [zero_add] using ((simulation n).par (simulation m)).wrap (relay f)

example (P : Policy) (hs : P.agent simulator) : RealizesIn P real ideal :=
  RealizesIn.of_simulates hs Negligible.zero simulation

example : Statistical (fun n => (real n).copies (n * n))
    (fun n => (ideal n).copies (n * n)) :=
  statistical.copies (PolynomiallyBounded.id.mul PolynomiallyBounded.id)

example (R F : Resource messages) (h : Statistical R.system F.system) :
    Nonempty ((Resource.sessions messages PolynomiallyBounded.id).obj R ⟶
      (Resource.sessions messages PolynomiallyBounded.id).obj F) :=
  ⟨(Resource.sessions messages PolynomiallyBounded.id).map
    (homOfLE (show R ≤ F from h))⟩

/-- A one-bit public output independent of the network. -/
noncomputable def output (b : Bool) : World notice notice where
  State := Unit
  init := PMF.pure ()
  honest _ _ := PMF.pure (b, ())
  adversary _ _ := PMF.pure (false, ())

/-- Ask the honest interface once and use its response as the verdict. -/
def read : Environment notice notice := .ask (.inl ()) .done

theorem read_output (b : Bool) (s : Converter notice notice) :
    ((output b).plug s).exec read = PMF.pure b := by
  simp only [World.exec, World.plug, World.handler, output, route, joint, PMF.pure_bind,
    PMF.bind_map, Function.comp_def, read, Script.run, onLeft, PMF.pure_map]
  refine Eq.trans ?_ (PMF.bind_const s.init (PMF.pure b))
  apply congrArg (PMF.bind _)
  funext x
  erw [PMF.pure_bind, PMF.pure_map]

theorem separated {ε : ℝ≥0∞} (h : ε < 1) :
    ¬ Realizes (output true) (output false) ε := by
  intro g
  obtain ⟨s, hs⟩ := g (.copy notice)
  have le := hs read
  rw [World.accept, World.accept, read_output, read_output, winProb_true, winProb_false] at le
  exact h.not_ge (by simpa [probabilityGap] using le)

end UCExamples
