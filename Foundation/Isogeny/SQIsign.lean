module

public import Foundation.Isogeny.SQIsign.Base
public import Foundation.Isogeny.SQIsign.Counters
public import Foundation.Isogeny.SQIsign.Distribution
public import Foundation.Isogeny.SQIsign.Encoding
public import Foundation.Isogeny.SQIsign.Faithful
public import Foundation.Isogeny.SQIsign.Factors
public import Foundation.Isogeny.SQIsign.Generate
public import Foundation.Isogeny.SQIsign.KeyMap
public import Foundation.Isogeny.SQIsign.Maximal
public import Foundation.Isogeny.SQIsign.Montgomery
public import Foundation.Isogeny.SQIsign.Openings
public import Foundation.Isogeny.SQIsign.Quantum
public import Foundation.Isogeny.SQIsign.Response
public import Foundation.Isogeny.SQIsign.Selection
public import Foundation.Isogeny.SQIsign.Stationary
public import Foundation.Isogeny.SQIsign.Wire

/-!
# SQIsign arithmetic

This optional module connects the lightweight signature game to quadratic
fields, public two-isogeny chains and the point maps of a Kani diagram.
-/

@[expose] public section

namespace SQIsign.Arithmetic

/-- Honest verification through both the geometric backend and the byte decoders. -/
theorem bytes_correct {S : Suite} (R : Arithmetic S) (I : Wire.Interface S)
    (split : R.Splitting) (sample : R.Generates) (k : S.Key × S.Secret)
    (hk : k ∈ S.keygen.support) {M : Type} (m : M) (H : S.Curve × M → S.Challenge) :
    ((S.sign k.1 k.2 m >>= fun σ =>
      I.verifyBytes (I.key k.1) m (I.encode σ)).run H) = PMF.pure true :=
  I.verifyBytes_correct (R.correct split sample) k hk m H

/-- Version with local tower and polarization obligations in place of factor recovery. -/
theorem verify_chain {S : Suite} (R : Arithmetic S) (I : Wire.Interface S)
    (B : R.Backend) (sample : R.Generates) (k : S.Key × S.Secret)
    (hk : k ∈ S.keygen.support) {M : Type} (m : M) (H : S.Curve × M → S.Challenge) :
    ((S.sign k.1 k.2 m >>= fun σ =>
      I.verifyBytes (I.key k.1) m (I.encode σ)).run H) = PMF.pure true :=
  R.bytes_correct I B.splitting sample k hk m H

/-- Honest acceptance through the product chain, both codecs and the complete
hash address, for every fixed byte-addressed oracle. -/
theorem verify_bytes {S : Suite} (R : Arithmetic S) (I : Wire.Interface S)
    (B : R.Backend) (sample : R.Generates) (k : S.Key × S.Secret)
    (hk : k ∈ S.keygen.support) (m : Wire.Bytes) (H : Wire.Bytes → S.Challenge) :
    ((I.part k.1).expose (S.sign k.1 k.2 m >>= fun σ =>
      I.verifyBytes (I.key k.1) m (I.encode σ))).run H = PMF.pure true :=
  I.hash_correct (R.correct B.splitting sample) k hk m H

end SQIsign.Arithmetic
