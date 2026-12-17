import RCompress.Formats.Brotli.Snapshots.Order.MaskTotals

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

structure Study where
  cursor : Cursor
  cost : Ledger

def measure (g : Gather) (v : Policy) (n len j : Nat) (s : Study) : Study :=
  let a := Scored.step g v n len j s.cursor
  let paid := decide (s.cursor.state.cost.solved < a.state.cost.solved)
  ⟨a,recordCost s.cost len (j+1) paid⟩

def audit (g : Gather) (v : Policy) (n : Nat) (xs : List Nat) (k : Nat) : Study :=
  k.fold (fun i _ => measure g v n xs.length i) ⟨Ranges.start n xs,{}⟩

theorem grow (g : Gather) (v : Policy) (n : Nat) (xs : List Nat) (k : Nat) :
    audit g v n xs (k+1) = measure g v n xs.length k (audit g v n xs k) := Nat.fold_succ ..

theorem measured (g : Gather) (v : Policy) (n : Nat) (xs : List Nat) (k : Nat) :
    let m := audit g v n xs k
    m.cursor = run g v n xs.length (Ranges.start n xs) k ∧ m.cost.Balanced := by
  induction k with
  | zero => exact ⟨rfl,init⟩
  | succ k ih =>
    have cont (s : Cursor) :
        run g v n xs.length s (k+1) = step g v n xs.length k (run g v n xs.length s k) :=
      Nat.fold_succ ..
    rw [grow]
    refine ⟨?_,invest ih.2 _ _ _⟩
    rw [cont,←ih.1];rfl

theorem common (g g' : Gather) (v : Policy) {n : Nat} {xs : List Nat}
    (ok : Scope n xs) (k : Nat) :
    audit g v n xs k = audit g' v n xs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [grow,grow,ih]
    have h : Ready xs k (audit g' v n xs k).cursor := by
      rw [(measured g' v n xs k).1,prefixEq g' v ok]
      exact (Ranges.prefixEq v ok k).1
    simp only [measure,stepEq g v ok h,stepEq g' v ok h]

theorem exactRun (g : Gather) (v : Policy) {n : Nat} {xs : List Nat} (ok : Scope n xs) :
    (audit g v n xs (Ranges.budget xs.length)).cursor.state =
      Prune.sweep independent v n xs (periods xs.length) := by
  rw [(measured ..).1]
  exact complete g v ok

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
