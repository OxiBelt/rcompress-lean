import RCompress.Cost.DonorCharge

namespace RCompress.Deflate.Variant.Donor
open LZ Wire PrefixCode RCompress.Deflate.Dynamic

variable {b : Books} {t : Token} {ts : List Token} {bs : Bits}

theorem initial (base : Base b) (input : Events b.ll b.dd ts bs) :
    bs.length = baseline b ts + histogram ts 285 * (extension b+5) := by
  have hint (us : List Token) : baseline b us = (body b.ll b.dd us).length :=
    (Training.body_price ..).symm
  rw [hint]
  unfold histogram
  induction input with
  | endCode term =>
    rcases encoding.mp term with ⟨_,rfl⟩|⟨_,bad,_⟩
    · simp [body,Training.left]
    · contradiction
  | @next t ts p tail one _ ih =>
    rw [next,body,List.length_append,List.length_append,ih]
    rcases encoding.mp one with ⟨item,rfl⟩|⟨d,eq,_,rfl⟩
    · have pos : 0 < width b.literals (Training.symbol t) := by
        cases t with
        | lit a => exact item
        | copy d n => exact item.2.2.2.2.1
      rw [List.count_cons_of_ne (Nat.ne_of_lt (below base pos))]
      omega
    · cases eq
      have new := std_cost b d
      have old := alt_cost b d
      rw [base.2.2.1] at new
      unfold standard at new
      unfold alternate at old
      rw [Training.symbol,last_index.1,List.count_cons_self,Nat.succ_mul]
      omega

theorem multiplicity (base : Base b) (input : Events b.ll b.dd ts bs) :
    histogram ts 285 = count258 ts := by
  unfold histogram
  induction input with
  | endCode => simp [Training.left,count258]
  | @next t ts p tail one _ ih =>
    rw [next]
    rcases encoding.mp one with ⟨item,rfl⟩|⟨d,eq,_,rfl⟩
    · have pos : 0 < width b.literals (Training.symbol t) := by
        cases t with
        | lit a => exact item
        | copy d n => exact item.2.2.2.2.1
      have lt := below base pos
      rw [List.count_cons_of_ne (Nat.ne_of_lt lt),ih]
      cases t with
      | lit => rfl
      | copy d n =>
        have ne : n ≠ 258 := by
          rintro rfl
          rw [Training.symbol,last_index.1] at lt
          contradiction
        rw [count258,ite_eq_right ne]
    · cases eq
      rw [Training.symbol,last_index.1,List.count_cons_self,ih,count258,ite_eq_left rfl]

variable {x : Choice}

theorem saves (base : Base b) (ok : Can b x) (input : Events b.ll b.dd ts bs)
    (keep : permits ts x) :
    (body (revise base ok).ll (revise base ok).dd ts).length < bs.length ↔
      price b ts x < count258 ts * (extension b+5) := by
  rw [predicted base ok input keep,initial base input,multiplicity base input,Nat.add_lt_add_iff_left]

theorem quick (base : Base b) (room : extension b < 15) :
    Can b ⟨284,true⟩ := by
  exact ⟨by decide,base.2.2.2,show extension b+1 ≤ 15 from room,fun _ => rfl⟩

theorem split284 (base : Base b) (room : extension b < 15) (input : Events b.ll b.dd ts bs) :
    (body (revise base (quick base room)).ll (revise base (quick base room)).dd ts).length +
        4 * count258 ts = bs.length + histogram ts 284 := by
  rw [predicted base (quick base room) input (Or.inl rfl),initial base input,price,
    multiplicity base input]
  change _ + (histogram ts 284 + _*(extension b+1)) + _ = _
  rw [Nat.mul_comm 4,Nat.mul_add,Nat.mul_add]
  omega

end RCompress.Deflate.Variant.Donor
