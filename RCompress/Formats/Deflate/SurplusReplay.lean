import RCompress.Cost.SurplusTotal

namespace RCompress.Deflate.Surplus
open LZ Wire PrefixCode PrefixCode.Dual RCompress.Deflate.Dynamic

def bodyBits (k : Nat) (merged : Bool) :=
  if merged then 65525*k+36 else 65527*k+31

variable {k : Nat} {merged : Bool} {b : Books}

theorem available (pos : 0 < k) (merged : Bool) : Ready fixedLL fixedD (symbols k merged) := by
  obtain ⟨_,path,_⟩ := realized pos
  cases merged with
  | false => exact fixed_ready path
  | true => rw [← proxy];exact Variant.Learn.fit (fixed_ready path) true

theorem active (pos : 0 < k) (merged : Bool) :
    Ready (books merged).ll (books merged).dd (symbols k merged) := by
  obtain ⟨_,path⟩ := Variant.Learn.witness (available pos merged)
    (List.replicate 32768 0) (by rw [List.length_replicate];exact Nat.le_refl _)
  refine Training.ready _ path (fun i m => (valid merged).2.2 i ((seen pos merged i).mp m)) ?_
  intro i mem
  rw [(fragments ..).1] at mem
  rw [List.eq_of_mem_replicate mem]
  exact show 0 < width [1] 0 by decide

theorem amount (k : Nat) (merged : Bool) (b : Books) :
    (body b.ll b.dd (symbols k merged)).length = cost k merged b +
      (k+1)*width b.distances 0 + (k*5 + if merged then 5 else 0) := by
  rw [Training.body_price,weighted,(fragments ..).1,(fragments ..).2]
  simp only [cost,PrefixCode.bill,List.map_replicate,sum_repeat]

theorem attained (k : Nat) (merged : Bool) :
    (body (books merged).ll (books merged).dd (symbols k merged)).length = bodyBits k merged := by
  rw [amount,cost,achieves,minimum,anchor,bodyBits]
  have dist : width (books merged).distances 0 = 1 := rfl
  rw [dist]
  cases merged <;> simp <;> omega

theorem lower (pos : 0 < k) (ok : Ready b.ll b.dd (symbols k merged)) :
    bodyBits k merged ≤ (body b.ll b.dd (symbols k merged)).length := by
  obtain ⟨ll,dd⟩ := Training.active _ ok
  have need : Required b.literals (support merged) :=
    fun i mem => ll i ((seen pos merged i).mpr mem)
  have first := best pos merged b need
  have live : 0 < width b.distances 0 := dd 0 (by rw [(fragments ..).1];simp)
  have second : k+1 ≤ (k+1)*width b.distances 0 := Nat.le_mul_of_pos_right _ live
  rw [← attained,amount,amount,show width (books merged).distances 0 = 1 by rfl]
  omega

theorem trainer (pos : 0 < k) (merged : Bool) :
    let ts := symbols k merged
    (body (Training.train ts).ll (Training.train ts).dd ts).length = bodyBits k merged := by
  have real := available pos merged
  have high := Variant.Learn.price real (active pos merged)
  rw [attained] at high
  exact Nat.le_antisymm high (lower pos (Variant.Learn.trained real))

end RCompress.Deflate.Surplus
