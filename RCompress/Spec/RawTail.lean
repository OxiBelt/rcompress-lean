import RCompress.Formats.Brotli.Store
import RCompress.Spec.AlignedData

namespace RCompress.Brotli.Raw
open Wire Resume

variable {keep : Bool} {e : Environment} {h : History} {last : Bool} {n k : Nat}
  {pad : Bits} {xs : Bytes}

theorem demand (keep : Bool) (e : Environment) (h : History) (last : Bool) (n : Nat)
    (xs : Bytes) (fits : xs.length ≤ n) :
    (pending keep e (put keep h xs) last (n-xs.length)).demand =
      (pending keep e h last n).demand := by
  cases keep <;> simp [pending,put,rawKind,Stage.demand,Header.size,History.put];omega

theorem cap (e : Environment) (h : History) (last keep : Bool) (n : Nat) (xs : Bytes) :
    (after e (put keep h (xs.take n)) last).demand ≤ (pending keep e h last n).demand := by
  rw [after_demand];cases keep <;> simp [pending,put,rawKind,Stage.demand,History.put,Header.size];omega

theorem step (safe : (pending keep e h last n).demand ≤ k) (small : pad.length < 8)
    (xs : Bytes) :
    pump k (pending keep e h last n) (form pad xs) =
      if valid pad ∧ n ≤ xs.length then
        pump k (after e (put keep h (xs.take n)) last) (unpack (xs.drop n))
      else ⟨pending keep e h last n,form pad xs⟩ := by
  have read := readRaw keep e h last n xs small
  split
  next yes =>
    rw [ite_eq_left yes] at read
    refine pump_more read (Nat.le_trans (cap ..) safe) (moves_iff.mpr (.inr (.inl ?_)))
    rw [after_rank];exact Nat.zero_lt_succ _
  next no =>
    rw [ite_eq_right no] at read
    exact pump_none read

def future (k : Nat) (c : Cursor) (input : Bytes) := (c.feed k input).finish

theorem outcome (safe : (pending keep e h last n).demand ≤ k) (small : pad.length < 8)
    (xs ys : Bytes) :
    future k ⟨pending keep e h last n,form pad xs⟩ ys =
      if valid pad ∧ n ≤ xs.length+ys.length then
        (pump k (after e (put keep h ((xs++ys).take n)) last)
          (unpack ((xs++ys).drop n))).finish
      else none := by
  simp only [future,Cursor.feed,more,step safe small,List.length_append]
  split <;> rfl

theorem invalid (safe : (pending keep e h last n).demand ≤ k) (small : pad.length < 8)
    (xs ys : Bytes) (bad : ¬valid pad) :
    future k ⟨pending keep e h last n,form pad xs⟩ ys = none := by
  simp [outcome safe small,bad]

theorem resume (safe : (pending keep e h last n).demand ≤ k) (small : pad.length < 8)
    (clean : valid pad) (part : xs.length ≤ n) (ys : Bytes) :
    future k ⟨pending keep e h last n,form pad xs⟩ ys =
    future k ⟨pending keep e (put keep h xs) last (n-xs.length),[]⟩ ys := by
  have left : (pending keep e (put keep h xs) last (n-xs.length)).demand ≤ k := by
    rwa [demand _ _ _ _ _ _ part]
  have done := outcome (pad := []) left (by decide) [] ys
  rw [outcome safe small]
  have pre : (xs++ys).take n = xs ++ ys.take (n-xs.length) := by
    rw [List.take_append,List.take_of_length_le part]
  have post : (xs++ys).drop n = ys.drop (n-xs.length) := by
    rw [List.drop_append,List.drop_eq_nil_of_le part,List.nil_append]
  have add : ∀ zs, put keep h (xs++zs) = put keep (put keep h xs) zs := by
    intro zs;cases keep <;> simp [put,put_append]
  have goal : valid [] := rfl
  simp only [goal,List.length_nil,Nat.zero_add,true_and,List.nil_append,form,unpack_nil] at done
  rw [done,pre,post,add]
  simp only [clean,true_and];split <;> split <;> first | rfl | omega

end RCompress.Brotli.Raw
