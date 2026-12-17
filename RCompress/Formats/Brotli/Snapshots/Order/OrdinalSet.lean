

import Init

namespace RCompress.Brotli.Snapshots.OrderDP

/-- An order-independent key for a set of original labels. -/
def key : List Nat → Nat
  | [] => 0
  | i::xs => 2^i ||| key xs

def members (n m : Nat) := (List.range n).filter m.testBit

theorem bit (xs : List Nat) (i : Nat) : (key xs).testBit i ↔ i ∈ xs := by
  induction xs with
  | nil => simp [key]
  | cons j xs ih => simp [key,Nat.testBit_two_pow,ih,eq_comm (a := j) (b := i)]

theorem respects {xs ys : List Nat} (same : xs.Perm ys) : key xs = key ys := by
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr (by rw [bit,bit,same.mem_iff])

theorem present {n m i : Nat} : i ∈ members n m ↔ i < n ∧ m.testBit i := by
  simp [members]

theorem unique (n m : Nat) : (members n m).Nodup := List.nodup_range.filter _

theorem decoded {m n : Nat} (small : m < 2^n) : key (members n m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [bit,present]
  by_cases h : i < n
  · simp [h]
  · have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h)
    simp [h,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small bound)]

theorem top (n : Nat) : members n (2^n-1) = List.range n := by
  apply List.filter_eq_self.mpr
  intro i h
  simpa [Nat.testBit_two_pow_sub_one] using List.mem_range.mp h

theorem bounded {n : Nat} {xs : List Nat} (h : ∀ i ∈ xs, i < n) : key xs < 2^n := by
  induction xs with
  | nil => exact Nat.two_pow_pos _
  | cons i xs ih =>
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) (h _ List.mem_cons_self))
      (ih (fun j mem => h j (List.mem_cons_of_mem _ mem)))

theorem covers (xs ys : List Nat) : key xs &&& key ys = key xs ↔ xs ⊆ ys := by
  constructor
  · intro eq i h
    have on := (bit xs i).mpr h
    have v := congrArg (fun n => Nat.testBit n i) eq
    simp only [Nat.testBit_and,on,Bool.true_and] at v
    exact (bit ys i).mp v
  · intro sub
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hit : i ∈ xs
    · simp [Nat.testBit_and,(bit xs i).mpr hit,(bit ys i).mpr (sub hit)]
    · have low : (key xs).testBit i = false := Bool.eq_false_iff.mpr (mt (bit xs i).mp hit)
      simp [low]

end RCompress.Brotli.Snapshots.OrderDP
