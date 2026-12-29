module

public import Foundation.UC.Family

/-!
# Restricted simulation and tests

A policy can constrain whole families rather than single instances. Its obligations concern
only programs built by the reductions. In particular, the simulator family must be admissible
before a test family is supplied. The negligible bound may depend on the test.
-/

@[expose] public section

namespace UC

open Foundation.Probability

/-- Adversaries, simulators or outer protocols at every parameter. -/
abbrev Agents (A B : Nat → Port) := ∀ n, Converter (A n) (B n)

/-- One family of interactive tests. -/
abbrev Tests (H A : Nat → Port) := ∀ n, Environment (H n) (A n)

/-- Closure laws required of an execution model. No indistinguishability is assumed. -/
structure Policy where
  /-- Permitted adversaries, simulators and outer protocols. -/
  agent : ∀ {A B}, Agents A B → Prop
  /-- Tests admitted by the model. -/
  test : ∀ {H A}, Tests H A → Prop
  /-- Systems that the environment can execute locally. -/
  localWorld : ∀ {H A}, Family H A → Prop
  /-- Forwarding is permitted. -/
  copy : ∀ A : Nat → Port, agent (fun n => Converter.copy (A n))
  /-- The simulator may run the original adversary. -/
  seq : ∀ {A B C} {a : Agents A B} {b : Agents B C}, agent a → agent b →
    agent (fun n => (a n).seq (b n))
  /-- Two private simulators may run side by side. -/
  par : ∀ {A B C D} {a : Agents A B} {b : Agents C D}, agent a → agent b →
    agent (fun n => (a n).par (b n))
  /-- Attaching a permitted simulator preserves local executability. -/
  plug : ∀ {H A B} {R : Family H A} {a : Agents A B}, localWorld R → agent a →
    localWorld (fun n => (R n).plug (a n))
  /-- Rename the ports visible to a test. -/
  swap : ∀ {H A} {Z : Tests H A}, test Z → test (fun n => (Z n).swap)
  /-- A test may execute the network converter internally. -/
  pull : ∀ {H A B} {a : Agents A B} {Z : Tests H B}, agent a → test Z →
    test (fun n => World.pull (a n).init ((a n).service (H n)) (Z n))
  /-- Run the right session locally in the first hybrid. -/
  right : ∀ {H K A B : Nat → Port} {V : Family K B}
    {Z : Tests (fun n => H n ⊞ K n) (fun n => A n ⊞ B n)}, localWorld V → test Z →
    test (fun n => World.pull (V n).init (World.frameR (H n) (A n) (V n)) (Z n))
  /-- Run the left session locally in the second hybrid. -/
  left : ∀ {H K A B : Nat → Port} {W : Family H A}
    {Z : Tests (fun n => H n ⊞ K n) (fun n => A n ⊞ B n)}, localWorld W → test Z →
    test (fun n => World.pull (W n).init (World.frameL (K n) (B n) (W n)) (Z n))

/-- The unrestricted policy requires no implementation witnesses. -/
def Policy.all : Policy where
  agent _ := True
  test _ := True
  localWorld _ := True
  copy _ := trivial
  seq _ _ := trivial
  par _ _ := trivial
  plug _ _ := trivial
  swap _ := trivial
  pull _ _ := trivial
  right _ _ := trivial
  left _ _ := trivial

variable {H K A B C D : Nat → Port} {P : Policy}

/-- Indistinguishability against each permitted family of environments. -/
def Indist (P : Policy) (R V : Family H A) : Prop :=
  ∀ Z : Tests H A, P.test Z →
    Negligible (fun n => probabilityGap ((R n).accept (Z n)) ((V n).accept (Z n)))

/-- One admissible simulator family must handle all admissible test families. -/
def RealizesIn (P : Policy) (R : Family H A) (F : Family H B) : Prop :=
  ∀ ⦃E : Nat → Port⦄ (a : Agents A E), P.agent a →
    ∃ s : Agents B E, P.agent s ∧
      Indist P (fun n => (R n).plug (a n)) (fun n => (F n).plug (s n))

namespace Indist

variable {R V W : Family H A}

theorem trans (h : Indist P R V) (g : Indist P V W) : Indist P R W :=
  fun Z hz => Negligible.mono (fun n => probabilityGap.triangle _ ((V n).accept (Z n)) _)
    ((h Z hz).add (g Z hz))

theorem congr (h : Indist P R V) (e : ∀ n Z, (V n).exec Z = (W n).exec Z) :
    Indist P R W := by
  intro Z hz
  simp only [World.accept, ← e]
  exact h Z hz

theorem plug (h : Indist P R V) {a : Agents A B} (ha : P.agent a) :
    Indist P (fun n => (R n).plug (a n)) (fun n => (V n).plug (a n)) := by
  intro Z hz
  simp only [World.accept, World.plug_eq, World.exec_extend]
  exact h _ (P.pull ha hz)

theorem swap (h : Indist P R V) :
    Indist P (fun n => (R n).swap) (fun n => (V n).swap) := by
  intro Z hz
  simp only [World.accept, World.exec_swap]
  exact h _ (P.swap hz)

theorem par {U F : Family K B} (h : Indist P R V) (g : Indist P U F)
    (hu : P.localWorld U) (hv : P.localWorld V) :
    Indist P (fun n => (R n).par (U n)) (fun n => (V n).par (F n)) := by
  apply trans (V := fun n => (V n).par (U n))
  · intro Z hz
    simp only [World.accept, World.exec_par_right]
    exact h _ (P.right hu hz)
  · intro Z hz
    simp only [World.accept, World.exec_par_left]
    exact g _ (P.left hv hz)

end Indist

namespace RealizesIn

variable {R : Family H A} {F : Family H B} {G : Family H C}

theorem dummy : RealizesIn P R F ↔
    ∃ s : Agents B A, P.agent s ∧ Indist P R (fun n => (F n).plug (s n)) := by
  constructor
  · intro h
    obtain ⟨s, hs, g⟩ := h _ (P.copy A)
    refine ⟨s, hs, fun Z hz => ?_⟩
    simpa only [World.accept, World.exec_copy] using g Z hz
  · rintro ⟨s, hs, g⟩ E a ha
    exact ⟨_, P.seq hs ha, (g.plug ha).congr fun n => (F n).exec_seq (s n) (a n)⟩

theorem refl (P : Policy) (R : Family H A) : RealizesIn P R R := by
  intro E a ha
  refine ⟨a, ha, fun Z _ => ?_⟩
  simp only [probabilityGap.self]
  exact Negligible.zero

/-- A common statistical bound lifts when the *same* simulator family is admissible. -/
theorem of_simulates {s : Agents B A} {ε : Nat → ENNReal} (hs : P.agent s)
    (he : Negligible ε) (h : ∀ n, Simulates (R n) (F n) (s n) (ε n)) : RealizesIn P R F :=
  dummy.mpr ⟨s, hs, fun Z _ => Negligible.mono (fun n => h n (Z n)) he⟩

theorem trans (h : RealizesIn P R F) (g : RealizesIn P F G) : RealizesIn P R G := by
  intro E a ha
  obtain ⟨s, hs, p⟩ := h a ha
  obtain ⟨t, ht, q⟩ := g s hs
  exact ⟨t, ht, p.trans q⟩

theorem wrap (h : RealizesIn P R F) {p : Agents H K} (hp : P.agent p) :
    RealizesIn P (fun n => (R n).wrap (p n)) (fun n => (F n).wrap (p n)) := by
  obtain ⟨s, hs, g⟩ := dummy.mp h
  exact dummy.mpr ⟨s, hs, (g.swap.plug hp).swap.congr fun n => (F n).exec_wrap_plug (s n) (p n)⟩

theorem par {U : Family K C} {V : Family K D} (h : RealizesIn P R F) (g : RealizesIn P U V)
    (hu : P.localWorld U) (hf : P.localWorld F) :
    RealizesIn P (fun n => (R n).par (U n)) (fun n => (F n).par (V n)) := by
  obtain ⟨s, hs, p⟩ := dummy.mp h
  obtain ⟨t, ht, q⟩ := dummy.mp g
  exact dummy.mpr ⟨_, P.par hs ht, (p.par q hu (P.plug hf hs)).congr
    fun n => (F n).exec_par_plug (V n) (s n) (t n)⟩

end RealizesIn

theorem Statistical.unrestricted {R : Family H A} {F : Family H B}
    (h : Statistical R F) : RealizesIn .all R F := by
  obtain ⟨ε, he, h⟩ := h
  intro E a _
  choose s hs using fun n => h n (a n)
  exact ⟨s, trivial, fun Z _ => Negligible.mono (fun n => hs n (Z n)) he⟩

end UC
