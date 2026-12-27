import Foundation.Crypto.Meta.General.ResourceSecurity

/-! Ordinary rules have positive arity. Every plan emits one program per
path, and every interpreted tree emits one certificate per program. -/
namespace CryptoLogic.General

theorem Plan.paths_pos {K : CodeSystem} {n : Nat} {M : Fin n → K.Machine} {m}
    (t : Plan K M m) : 0 < t.paths.length := by
  induction t with
  | hypothesis => exact Nat.zero_lt_one
  | unary c child ih => simpa only [paths_unary, List.length_map] using ih
  | binary c d l r hl hr =>
      simp only [paths_binary, List.length_append, List.length_map]
      omega

namespace Plan

variable {K : CodeSystem} {length : Nat} {machines : Fin length → K.Machine}

theorem run_length {m} (plan : Plan K machines m) (code : K.Code m) :
    (plan.run code).length = plan.paths.length := by
  rw [← plan.paths_run, List.length_map]

theorem run_ne_nil {m} (plan : Plan K machines m) (code : K.Code m) : plan.run code ≠ [] := by
  apply List.ne_nil_of_length_pos
  rw [run_length]
  exact plan.paths_pos

end Plan
end CryptoLogic.General
