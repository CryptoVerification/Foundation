module

public import Foundation.UC.PPT.Machine

/-!
# Uniform networks of cell machines

The three inductive predicates generate finite networks, never arbitrary families of
host functions. Wires can also forward an opaque type without inspecting its contents.
-/

@[expose] public section

namespace UC.PPT

open CHK.PPT

/-- Finite adversary and simulator networks. -/
inductive Agent : {A B : Nat → Port} → Agents A B → Prop where
  /-- Run a fixed cell program. -/
  | code (i j : Shape) (p : Code) : Agent (agent i j p)
  /-- A physical forwarding wire. -/
  | copy (A : Nat → Port) : Agent (fun n => Converter.copy (A n))
  /-- Connect two networks in series. -/
  | seq {A B C} {a : Agents A B} {b : Agents B C} (x : Agent a) (y : Agent b) :
      Agent (fun n => (a n).seq (b n))
  /-- Connect two networks on disjoint ports. -/
  | par {A B C D} {a : Agents A B} {b : Agents C D} (x : Agent a) (y : Agent b) :
      Agent (fun n => (a n).par (b n))

/-- Local systems usable in hybrid experiments. -/
inductive Local : {H A : Nat → Port} → Family H A → Prop where
  /-- Run one of two fixed programs on each activation. -/
  | code (h a : Shape) (p q : Code) : Local (world h a p q)
  /-- Route network activations through a converter. -/
  | plug {H A B} {R : Family H A} {a : Agents A B} (r : Local R) (x : Agent a) :
      Local (fun n => (R n).plug (a n))
  /-- Dispatch activations to two separately initialized systems. -/
  | par {H K A B} {R : Family H A} {V : Family K B} (r : Local R) (v : Local V) :
      Local (fun n => (R n).par (V n))
  /-- Change only the names of the interfaces. -/
  | swap {H A} {R : Family H A} (r : Local R) : Local (fun n => (R n).swap)

/-- Finite interacting tests including the reductions used by UC composition. -/
inductive Test : {H A : Nat → Port} → Tests H A → Prop where
  /-- Begin with a fixed environment program. -/
  | code (h a : Shape) (p : Code) : Test (test h a p)
  /-- Exchange port labels. -/
  | swap {H A} {Z : Tests H A} (z : Test Z) : Test (fun n => (Z n).swap)
  /-- Execute a network converter inside a test. -/
  | pull {H A B} {a : Agents A B} {Z : Tests H B} (x : Agent a) (z : Test Z) :
      Test (fun n => World.pull (a n).init ((a n).service (H n)) (Z n))
  /-- Run the right world locally. -/
  | right {H K A B : Nat → Port} {V : Family K B}
      {Z : Tests (fun n => H n ⊞ K n) (fun n => A n ⊞ B n)} (v : Local V) (z : Test Z) :
      Test (fun n => World.pull (V n).init (World.frameR (H n) (A n) (V n)) (Z n))
  /-- Run the left world locally. -/
  | left {H K A B : Nat → Port} {W : Family H A}
      {Z : Tests (fun n => H n ⊞ K n) (fun n => A n ⊞ B n)} (w : Local W) (z : Test Z) :
      Test (fun n => World.pull (W n).init (World.frameL (K n) (B n) (W n)) (Z n))

/-- The concrete policy for uniform cell networks. -/
def policy : Policy where
  agent := Agent
  test := Test
  localWorld := Local
  copy := Agent.copy
  seq := Agent.seq
  par := Agent.par
  plug := Local.plug
  swap := Test.swap
  pull := Test.pull
  right := Test.right
  left := Test.left

/-- UC with one finite simulator network fixed before the test network is chosen. -/
def Secure {H A B} (R : Family H A) (F : Family H B) := RealizesIn policy R F

end UC.PPT
