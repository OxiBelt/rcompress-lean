import RCompress.Prefix.PrefixThreshold

namespace RCompress.PrefixCode.Threshold
open Wire

def tally (ws : List Nat) (bs : Bits) (m : Nat) : Nat :=
  (List.range (m+1)).countP fun i => decide (pending ws bs i)

def consume (m w : Nat) (bs : Bits) : Option Bits :=
  if w ≤ m then some (bs.drop w) else none

def skip (ws : List Nat) (d : Nat) (bs : Bits) :=
  let m := (bs.take d).length
  consume m (tally ws bs m) bs

variable {ws : List Nat} {bs tail : Bits} {k m d : Nat}

theorem first (ws : List Nat) (bs : Bits) : pending ws bs 0 := by
  simp [pending,rank,openAt,base,used,value]

theorem shape_mask (ok : Fits ws d) (depth : m ≤ d) (room : m ≤ bs.length) :
    0 < tally ws bs m ∧ tally ws bs m ≤ m+1 ∧
    ∀ i, i ≤ m → (pending ws bs i ↔ i < tally ws bs m) := by
  induction m with
  | zero =>
    have eq : tally ws bs 0 = 1 := by simp [tally,first]
    simp [eq,first]
  | succ m ih =>
    obtain ⟨pos,bound,earlier⟩ := ih (by omega) (by omega)
    have step : tally ws bs (m+1) =
        tally ws bs m + if pending ws bs (m+1) then 1 else 0 := by
      rw [tally,List.range_succ,List.countP_append]
      simp [tally]
    rw [step]
    by_cases yes : pending ws bs (m+1)
    · rw [ite_eq_left yes]
      have endOk := (earlier m (by omega)).mp (backwards ok depth room yes)
      refine ⟨by omega,by omega,fun i le => ?_⟩
      by_cases eq : i = m+1
      · rw [eq,iff_true_intro yes,true_iff]; omega
      · rw [earlier i (by omega)]; omega
    · rw [ite_eq_right yes,Nat.add_zero]
      refine ⟨pos,by omega,fun i le => ?_⟩
      by_cases eq : i = m+1
      · rw [eq,iff_false_intro yes,false_iff]; omega
      · exact earlier i (by omega)

theorem tally_iff (ok : Fits ws d) (depth : m ≤ d) (room : m ≤ bs.length)
    (le : k ≤ m) :
    tally ws bs m = k ↔ ∃ i, Shape .longerFirst ws i (bs.take k) := by
  obtain ⟨pos,_,mask⟩ := shape_mask ok depth room
  cases k with
  | zero =>
    constructor
    · intro eq; omega
    · rintro ⟨i,w,⟨_,pos⟩,code⟩
      have empty : 0 = w := by simpa using code.1
      omega
  | succ k =>
    rw [← crossed ok (by omega) (by omega),mask k (by omega),mask (k+1) le]
    omega

theorem skip_iff (ok : Fits ws d) :
    skip ws d bs = some tail ↔ ∃ i front, Shape .longerFirst ws i front ∧ bs = front ++ tail := by
  let m := (bs.take d).length
  have depth : m ≤ d := by simp only [m,List.length_take]; omega
  have room : m ≤ bs.length := by simp only [m,List.length_take]; omega
  change consume m (tally ws bs m) bs = some tail ↔ _
  constructor
  · intro e
    unfold consume at e
    split at e
    next le =>
      cases e
      obtain ⟨i,hit⟩ := (tally_iff ok depth room le).mp rfl
      exact ⟨i,_,hit,(List.take_append_drop ..).symm⟩
    next => contradiction
  · rintro ⟨i,front,hit,rfl⟩
    have le : front.length ≤ m := by
      obtain ⟨w,p,code⟩ := hit
      have := p.depth_le ok
      have len : front.length = w := by simpa using code.1
      simp only [m,List.length_take,List.length_append]; omega
    have eq := (tally_iff ok depth room le).mpr ⟨i,by rwa [List.take_left]⟩
    rw [eq,consume,ite_eq_left le,List.drop_left]

theorem skip_eq (ok : Fits ws d) (bs : Bits) :
    skip ws d bs = ((fastBook .longerFirst ws ok).parse bs).map Prod.snd := by
  apply Option.ext
  intro tail
  rw [skip_iff ok,Option.map_eq_some_iff]
  constructor
  · rintro ⟨i,f,hit,eq⟩
    exact ⟨(i,tail),((fastBook .longerFirst ws ok).reading ..).mpr ⟨f,hit,eq⟩,rfl⟩
  · rintro ⟨⟨i,rest⟩,got,rfl⟩
    exact ⟨i,((fastBook .longerFirst ws ok).reading ..).mp got⟩

end RCompress.PrefixCode.Threshold
