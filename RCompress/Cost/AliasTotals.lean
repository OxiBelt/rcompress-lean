import RCompress.Algorithms.AliasPick
import RCompress.Cost.AliasFee

namespace RCompress.Deflate.Variant
open Wire LZ RCompress.Deflate.Dynamic

def count258 : List Token → Nat
  | [] => 0
  | .copy _ n::ts => if n = 258 then count258 ts+1 else count258 ts
  | .lit _::ts => count258 ts

variable {b : Books} {ts : List Token} {bs : Bits}

theorem total (ok : Ready b.ll b.dd ts) :
    (shortest b ts).length + (count258 ts)*saving b = (body b.ll b.dd ts).length := by
  induction ts with
  | nil => simp [shortest,count258,pick,body]
  | cons t ts ih =>
    obtain ⟨item,rest⟩ := ready_cons.mp ok
    specialize ih rest
    rw [body,shortest,List.length_append,List.length_append]
    cases t with
    | lit a =>
      have hit : pick b (some (.lit a)) = emit b.ll b.dd (some (.lit a)) := rfl
      rw [count258,hit];omega
    | copy d n =>
      by_cases full : n = 258
      · subst n
        have cheap := exact_saving ((strict_iff b d).mp item).2 d
        unfold standard at cheap
        rw [count258,ite_eq_left rfl,Nat.succ_mul]
        omega
      · have eq : pick b (some (.copy d n)) = emit b.ll b.dd (some (.copy d n)) := by
          unfold pick;split <;> grind
        have no : count258 (.copy d n::ts) = count258 ts := by rw [count258,ite_eq_right full]
        rw [no,eq];omega

theorem limit (ok : Ready b.ll b.dd ts) :
    (body b.ll b.dd ts).length ≤ (shortest b ts).length + 9*count258 ts := by
  have := Nat.mul_le_mul_left (count258 ts) (bound b)
  rw [← total ok,Nat.mul_comm 9]
  omega

theorem count_length (ts : List Token) : 258*count258 ts ≤ (ts.map Token.size).sum := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    rw [List.map_cons,List.sum_cons]
    cases t with
    | lit => rw [count258];omega
    | copy d n =>
      rw [Token.size]
      rw [count258];split <;> omega

end RCompress.Deflate.Variant
