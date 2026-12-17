import RCompress.Formats.Brotli.Segmentation.TableComposition

namespace RCompress.Brotli.Segment

theorem top (d : Nat) (f : Nat → Nat) (k : Nat) :
    encode d f (k+1) = encode d f k+d^k*f k := by
  induction k generalizing f with
  | zero => simp [encode]
  | succ k ih =>
    conv => rhs;lhs;rw [encode]
    rw [encode,ih (fun i => f (i+1)),Nat.mul_add,Nat.pow_succ',
      Nat.mul_assoc,Nat.add_assoc]

theorem clip {d : Nat} {f : Nat → Nat} (h : Bounded d f d) (pos : 0 < d) :
    encode d f d % d^(d-1) = encode d f (d-1) := by
  have room : Bounded d f (d-1) := fun i lt => h i (by omega)
  have splitAt := top d f (d-1)
  rw [Nat.sub_add_cancel pos] at splitAt
  rw [splitAt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (limit room)]

/-- The first digit chooses one suffix outcome. The rest of the table
    is the suffix table with its last digit removed. -/
def prepend (d x c : Nat) := digit d c x + d*(c % d^(d-1))

theorem prepend_eq {d x : Nat} {xs : List Nat} (lo : x < d) (ok : Accepts d xs) :
    prepend d x (table d xs) = table d (x::xs) := by
  have pos : 0 < d := by omega
  rw [prepend,look ok lo]
  have suffix := clip (f := fun i => run i xs) (fun _ h => stays ok h) pos
  rw [table,suffix]
  change _ = encode d (fun q => run q (x::xs)) d
  conv => rhs;arg 3;rw [← Nat.sub_add_cancel pos]
  rw [encode]
  simp [step]

theorem headIsFree (d x : Nat) (xs : List Nat) :
    digit d (prepend d x (table d xs)) 0 = digit d (table d xs) x := by
  by_cases h : d = 0
  · simp [h,digit,prepend]
  · rw [digit,Nat.pow_zero,Nat.div_one,prepend,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (indexBound (Nat.pos_of_ne_zero h) _ _)]

end RCompress.Brotli.Segment
