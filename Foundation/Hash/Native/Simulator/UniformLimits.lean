module

public import Foundation.Hash.Native.Simulator.UniformReply

/-!
# Polynomial bounds for the uniform simulator

Public polynomial bounds of the width-independent stack controller.
-/

@[expose] public section

namespace Foundation.Hash.Native.SimulatorUniform
open Machine CryptoOracle CryptoOracle.Interactive Foundation.Probability TimedExecution
open SimulatorIdealService
set_option maxHeartbeats 1000000
variable {n κ : Nat} {State : Type}

def insertionTime (n : Nat) := 1 + (n + 1)
def localTime (n : Nat) := n + 1 + insertionTime n
def transferTime (n len : Nat) := (2 * len + 2) + ((2 * len + 3 * n + 7) + (localTime n + 1))
def iterationTime (n κ count : Nat) := (n + 1) + (count * (n + 2) + 1) + (κ + 1)
def rebuildTime (n κ count : Nat) :=
  (count + 1) * iterationTime n κ count + transferTime n (requestLimit κ count)
def searchTime (n κ count : Nat) :=
  count * (n + κ + 3) + (1 + (κ + 1) + rebuildTime n κ count)
def uniformTime (n κ count : Nat) := (n + 1 + (κ + 1)) + searchTime n κ count

def uniformExtent (n κ count : Nat) :=
  n + κ + count + 3 + uniformTime n κ count * (n + 5)
def uniformSpace (n κ count : Nat) :=
  1024 * (uniformExtent n κ count + 1) * (uniformExtent n κ count + 1)

theorem uniformTime_mono {n κ m n' κ' m' : Nat} (hn : n ≤ n') (hk : κ ≤ κ') (hm : m ≤ m') :
    uniformTime n κ m ≤ uniformTime n' κ' m' := by
  unfold uniformTime searchTime rebuildTime iterationTime transferTime localTime
    insertionTime requestLimit
  gcongr

theorem uniformSpace_mono {n κ m n' κ' m' : Nat} (hn : n ≤ n') (hk : κ ≤ κ') (hm : m ≤ m') :
    uniformSpace n κ m ≤ uniformSpace n' κ' m' := by
  have h := uniformTime_mono hn hk hm
  unfold uniformSpace uniformExtent
  gcongr

theorem uniformTime_polynomial {n κ m : Nat → Nat}
    (hn : PolynomiallyBounded n) (hk : PolynomiallyBounded κ) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun i => uniformTime (n i) (κ i) (m i)) := by
  have h1 := PolynomiallyBounded.const 1
  have h2 := PolynomiallyBounded.const 2
  have h3 := PolynomiallyBounded.const 3
  have hv := (hn.add h1).add (h1.add (hn.add h1))
  have hr := (hm.mul ((h2.mul hk).add h2)).add h1
  have hc := ((h2.mul hr).add h2).add ((((h2.mul hr).add (h3.mul hn)).add
    (PolynomiallyBounded.const 7)).add (hv.add h1))
  have hi := ((hn.add h1).add ((hm.mul (hn.add h2)).add h1)).add (hk.add h1)
  have hb := ((hm.add h1).mul hi).add hc
  have hs := (hm.mul ((hn.add hk).add h3)).add ((h1.add (hk.add h1)).add hb)
  exact ((hn.add h1).add (hk.add h1)).add hs

theorem uniformSpace_polynomial {n κ m : Nat → Nat}
    (hn : PolynomiallyBounded n) (hk : PolynomiallyBounded κ) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun i => uniformSpace (n i) (κ i) (m i)) := by
  have ht := uniformTime_polynomial hn hk hm
  have hc := ((((hn.add hk).add hm).add (PolynomiallyBounded.const 3)).add
    (ht.mul (hn.add (PolynomiallyBounded.const 5)))).add (PolynomiallyBounded.const 1)
  exact ((PolynomiallyBounded.const 1024).mul hc).mul hc

end Foundation.Hash.Native.SimulatorUniform
