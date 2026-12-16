import RCompress.Formats.Deflate.Coupled.ZeroPrefix

namespace RCompress.Deflate.Coupled
open RCompress.Deflate.Dynamic Wire Describe
variable {p : Prices} {prev : Option Nat} {rs : List Run} {xs : List Nat} {n : Nat}

theorem direct (ok : Plan p prev (0::xs) rs) (tiny : xs.length ≤ 1) :
    ∃ tail, Plan p (some 0) xs tail ∧ 0 < p 0 ∧ cost p rs = p 0 + cost p tail := by
  obtain ⟨r,rest,tail,rfl,head,eq,run,more⟩ := ok.start
  have size := congrArg List.length run
  rw [List.length_append,List.length_replicate] at size
  have one : r.symbol < 16 := by
    unfold Run.count at size
    split at size
    next small => exact small
    split at size <;> omega
  have zero : r.symbol = 0 := by simpa [Run.value,one] using eq
  have charge : Describe.charge p r = p 0 := by rw [Describe.charge,zero];rfl
  have high := head.1
  rw [zero] at high
  simp [Run.count,one] at run
  subst xs
  exact ⟨tail,more,high,by rw [cost_cons,charge]⟩

theorem two_direct (ok : Plan p prev (List.replicate 2 0) rs) :
    0 < p 0 ∧ cost p rs = 2*p 0 := by
  obtain ⟨us,a,on,pay⟩ := direct (xs := [0]) ok (by decide)
  obtain ⟨vs,c,_,next⟩ := direct (xs := []) a (by decide)
  rw [c.nil] at next
  have base : cost p [] = 0 := rfl
  exact ⟨on,by omega⟩

theorem tail (ok : Plan p prev xs rs) (after : 1 ≤ xs.length) : 1 ≤ cost p rs := by
  cases ok with
  | empty => contradiction
  | @step prev r xs rs legal next =>
    rw [cost_cons,Describe.charge]
    have := legal.1
    omega

end RCompress.Deflate.Coupled
