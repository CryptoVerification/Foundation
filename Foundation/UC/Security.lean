module

public import Foundation.UC.Composition

/-!
# Simulation security for reactive protocols

The simulator is chosen after the adversary and before the environment. The forwarding
adversary suffices, even for a single adversary with joint state across many sessions.
-/

@[expose] public section

namespace UC

open Foundation.Probability
open scoped ENNReal

variable {H K A B C D E : Port} {R : World H A} {F : World H B} {G : World H C}
    {U : World K D} {V : World K E} {ε δ : ℝ≥0∞}

/-- A concrete simulator for the forwarding adversary, common to every environment. -/
def Simulates (R : World H A) (F : World H B) (s : Converter B A) (ε : ℝ≥0∞) : Prop :=
  R.Near (F.plug s) ε

/-- Statistical UC in the typed activation model. The external interface of the adversary
is arbitrary. The simulator must expose that same interface to every environment. -/
def Realizes (R : World H A) (F : World H B) (ε : ℝ≥0∞) : Prop :=
  ∀ ⦃P : Port⦄ (a : Converter A P), ∃ s : Converter B P,
    ∀ Z : Environment H P, probabilityGap ((R.plug a).accept Z) ((F.plug s).accept Z) ≤ ε

namespace Simulates

variable {s : Converter B A} {t : Converter C B} {v : Converter E D}

/-- A single simulator works for every environment after composing with the real adversary. -/
theorem against (h : Simulates R F s ε) (a : Converter A D) :
    (R.plug a).Near (F.plug (s.seq a)) ε :=
  (World.Near.plug h a).congr (F.exec_seq s a)

theorem realizes (h : Simulates R F s ε) : Realizes R F ε :=
  fun ⦃_⦄ a => ⟨s.seq a, h.against a⟩

theorem refl (R : World H A) : Simulates R R (.copy A) 0 :=
  (World.Near.refl R).congr fun Z => (R.exec_copy Z).symm

theorem trans (h : Simulates R F s ε) (g : Simulates F G t δ) :
    Simulates R G (t.seq s) (ε + δ) :=
  World.Near.trans h (g.against s)

theorem par (h : Simulates R F s ε) (g : Simulates U V v δ) :
    Simulates (R.par U) (F.par V) (s.par v) (ε + δ) :=
  (World.Near.par h g).congr (F.exec_par_plug V s v)

theorem wrap (h : Simulates R F s ε) (p : Converter H K) :
    Simulates (R.wrap p) (F.wrap p) s ε :=
  (World.Near.wrap h p).congr (F.exec_wrap_plug s p)

end Simulates

namespace Realizes

/-- It suffices to simulate the forwarding adversary. -/
theorem dummy : Realizes R F ε ↔ ∃ s, Simulates R F s ε := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := h (.copy A)
    refine ⟨s, fun Z => ?_⟩
    specialize hs Z
    unfold World.accept at hs
    rw [World.exec_copy] at hs
    exact hs
  · rintro ⟨s, hs⟩
    exact hs.realizes

theorem refl (R : World H A) : Realizes R R 0 := (Simulates.refl R).realizes

theorem mono (h : Realizes R F ε) (le : ε ≤ δ) : Realizes R F δ := by
  intro P a
  obtain ⟨s, hs⟩ := h a
  exact ⟨s, fun Z => (hs Z).trans le⟩

theorem trans (h : Realizes R F ε) (g : Realizes F G δ) : Realizes R G (ε + δ) := by
  obtain ⟨_, p⟩ := dummy.mp h
  obtain ⟨_, q⟩ := dummy.mp g
  exact (p.trans q).realizes

/-- The attacker of the combined system need not split into separate attackers. -/
theorem par (h : Realizes R F ε) (g : Realizes U V δ) :
    Realizes (R.par U) (F.par V) (ε + δ) := by
  obtain ⟨_, p⟩ := dummy.mp h
  obtain ⟨_, q⟩ := dummy.mp g
  exact (p.par q).realizes

theorem wrap (h : Realizes R F ε) (p : Converter H K) :
    Realizes (R.wrap p) (F.wrap p) ε := by
  obtain ⟨_, s⟩ := dummy.mp h
  exact (s.wrap p).realizes

/-- Replace two ideal dependencies, then apply the security proof of the outer protocol. -/
theorem compose {L : Port} {G : World C L} {η : ℝ≥0∞} (h : Realizes R F ε) (g : Realizes U V δ)
    (p : Converter (H ⊞ K) C) (outer : Realizes ((F.par V).wrap p) G η) :
    Realizes ((R.par U).wrap p) G (ε + δ + η) :=
  ((h.par g).wrap p).trans outer

end Realizes
end UC
