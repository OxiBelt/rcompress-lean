import RCompress.Formats.Brotli.Snapshots.Order.MaskCursor

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

def upto (k : Nat) := (List.range k).map (· + 1)

def run (v : Policy) (n : Nat) (xs : List Nat) (k : Nat) :=
  k.fold (fun j _ => step v n xs j) (start n xs)

theorem again (v : Policy) (n : Nat) (xs : List Nat) (k : Nat) :
    run v n xs (k+1) = step v n xs k (run v n xs k) := Nat.fold_succ ..

variable (v : Policy) {n : Nat} {xs : List Nat}

theorem prefixEq (ok : Scope n xs) (k : Nat) :
    Ready xs k (run v n xs k) ∧
      (run v n xs k).state = Prune.sweep independent v n xs (upto k) := by
  induction k with
  | zero => exact ⟨base n xs,rfl⟩
  | succ k ih =>
    rw [again]
    have ext : upto (k+1) = upto k ++ [k+1] := by
      rw [upto,upto,List.range_succ,List.map_append,List.map_singleton]
    refine ⟨maintains v ok ih.1,?_⟩
    rw [chargeStep v ok ih.1,ih.2,ext]
    simp only [Prune.sweep,scan,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem stages (ok : Scope n xs) (k : Nat) :
    (run v n xs k).doubles = k.log2 := by
  cases k with
  | zero => rfl
  | succ k =>
    have h := (prefixEq v ok (k+1)).1
    have s := h.1.1
    rw [Nat.max_eq_right (by omega : 1 ≤ k+1),h.2] at s
    apply Eq.symm
    rw [Nat.log2_eq_iff (by omega : k+1 ≠ 0),Nat.pow_succ,Nat.mul_comm]
    exact s

theorem residentSize (ok : Scope n xs) (k : Nat) :
    (run v n xs k).table.masks.size = groups xs :=
  (prefixEq v ok k).1.1.2.1

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
