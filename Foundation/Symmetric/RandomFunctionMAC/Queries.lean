module

public import Foundation.Symmetric.RandomFunctionMAC.Schedules

/-!
# A query program for MAC schedules

Fixed query program shared by the schedule and native execution proofs.
-/

@[expose] public section

namespace Foundation.Symmetric.RandomFunctionMACSchedules.ThreeQueries
open CryptoOracle

/-- Three signing queries: one depends on a local coin, one on the first tag,
and one repeats the first query. Message 7 is then forged. -/
def attack : Program (Fin 8) (Fin 256) (Fin 8 × Fin 256) :=
  .coin fun coin =>
    let first : Fin 8 := if coin then 0 else 1
    .query first fun tag =>
      .query (if tag.val % 2 = 0 then 2 else 3) fun second =>
        .query first fun repeated =>
          .done (7, if coin then repeated else second)

theorem attack_queries : attack.BoundedQueries 3 :=
  .coin _ _ (fun _ => .query _ _ 2 (fun _ => .query _ _ 1 (fun _ =>
    .query _ _ 0 (fun _ => .done _ 0))))

theorem reduction_queries : (checkedAttack [] attack).BoundedQueries 4 :=
  checkedAttack_queries attack_queries []

end Foundation.Symmetric.RandomFunctionMACSchedules.ThreeQueries
