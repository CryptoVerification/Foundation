module

public import Foundation.Crypto.Diagram.Normalize
public import Foundation.Crypto.Logic.Polygraph.ExperimentSyntax
public import Foundation.Symmetric.PRG.Polygraph

/-!
# Paths in the PRG encryption diagram

The existing local PRG proof uses the general experiment/path APIs.
Uniform-pad equality is a distribution transformation; computational
replacement retains its masking compiler and its complete witness map.
-/

@[expose] public section

namespace Foundation.Symmetric.Generator.Polygraph

open CryptoLogic.Polygraph
open CryptoLogic.General CryptoLogic.General.Backends

noncomputable def idealPadPath (G : Generator) (n : Nat) (I : G.Messages n) (side : Bool) :
    Experiment.ExactPath (.sample (idealPad G n I side)) (.sample (G.ideal n)) :=
  .step (.distribution (idealPad_eq G n I side))

noncomputable def replacementPath (G : Generator) (time : Nat → Nat) (side : Bool) :
    Experiment.ComputationalPath (object G time (.masked side)) (object G time .prg) :=
  .reduction (replacement G time side)

def normalizedProof := Crypto.Diagram.normalize proof

def normalizationPath : Crypto.Diagram.StructuralPath proof normalizedProof :=
  Crypto.Diagram.normalizePath proof

theorem normalized_run (code : _root_.Machine.Program) :
    Crypto.Diagram.run normalizedProof code = Crypto.Diagram.run proof code :=
  Crypto.Diagram.normalize_run proof code

theorem normalized_loss (G : Generator) (time : Nat → Nat) (F : InstanceFamily G.encryptionGoal) :
    Crypto.Diagram.loss (interpretation G time F) normalizedProof =
      Crypto.Diagram.loss (interpretation G time F) proof :=
  Crypto.Diagram.normalize_loss proof (interpretation G time F)

theorem normalized_witnesses (G : Generator) (time : Nat → Nat)
    (F : InstanceFamily G.encryptionGoal) (A)
    (W : (object G time .encryption).Witness F A) :
    Crypto.Diagram.runWitnesses (interpretation G time F) normalizedProof A W =
      Crypto.Diagram.runWitnesses (interpretation G time F) proof A W :=
  Crypto.Diagram.normalize_witnesses proof (interpretation G time F) A W

end Foundation.Symmetric.Generator.Polygraph
