module

public import Foundation.Isogeny.SQIsign.Arithmetic
public import Foundation.Isogeny.SQIsign.Encoding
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

end SQIsign.Arithmetic
