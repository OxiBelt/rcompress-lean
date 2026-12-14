import RCompress.Algorithms.AlignMenu

namespace RCompress.Deflate.Splice.Align
open Wire

variable {p q b : Nat}

theorem direct (p : Nat) : Action.direct ∈ menu p := by
  unfold menu;repeat' first | split | simp

/-- If the reference aligns, we can align no later with no
    greater block count. The stored option preserves the block
    budget where the cheapest choice needs two or three. -/
def select (p b : Nat) :=
  if p%8 = 0 then some Action.direct
  else if b = 0 then none
  else if p%2 = 0 ∧ ticks p ≤ b then some Action.fixed else some Action.stored

theorem member {a : Action} (ok : select p b = some a) :
    a ∈ menu p ∧ (pieces p a).length ≤ b ∧ endAt p (pieces p a)%8 = 0 := by
  rw [select] at ok
  split at ok
  next yes =>
    cases ok
    exact ⟨direct _,Nat.zero_le _,yes⟩
  next no =>
    split at ok
    next => contradiction
    next room =>
      split at ok
      next good =>
        cases ok
        refine ⟨?_,by rw [pieces,List.length_replicate];exact good.2,?_⟩
        · rw [menu,ite_eq_right no,ite_eq_left good.1];split <;> simp
        · rw [pieces,fixedPrice,ticks,padding];omega
      next bad =>
        cases ok
        have ex : p%8 ≠ 6 := by unfold ticks padding at bad;omega
        refine ⟨?_,by change 1 ≤ b;omega,?_⟩
        · rw [menu,ite_eq_right no,ite_eq_right ex];split <;> simp
        · rw [pieces,rawPrice,padding];omega

theorem matchAt (ok : Reach p q b) (aligned : q%8 = 0) :
    ∃ a, select p b = some a ∧ endAt p (pieces p a) ≤ q := by
  have small := least ok aligned
  rw [select]
  split
  next => exact ⟨_,rfl,ok.1⟩
  next notYet =>
    split
    next none =>
      obtain ⟨_,⟨m,_,_,eq⟩|_⟩ := ok <;> omega
    next =>
      split
      next good =>
        rw [cost,ite_eq_left good.1] at small
        exact ⟨_,rfl,by rw [pieces,fixedPrice];exact small⟩
      next bad =>
        obtain ⟨le,short|long⟩ := ok
        · obtain ⟨m,h,_,e⟩ := short
          have := evenCost m (e.trans aligned)
          omega
        · exact ⟨_,rfl,by rw [pieces,rawPrice,padding];omega⟩

theorem capped {r : Dynamic.Rule} {xs : List Piece} (valid : Parts r xs [])
    (cap : xs.length ≤ b) (stop : endAt p xs%8 = 0) :
    ∃ a, select p b = some a ∧ endAt p (pieces p a) ≤ endAt p xs := by
  have h := allowed valid rfl p
  obtain ⟨le,h|h⟩ := h
  · obtain ⟨m,count,rest⟩ := h
    exact matchAt ⟨le,.inl ⟨m,Nat.le_trans count cap,rest⟩⟩ stop
  · exact matchAt (room h.1 _ (by omega)) stop

theorem choose (ok : Reach p q b) :
    ∃ a ∈ menu p, (pieces p a).length ≤ b ∧
      Reach (endAt p (pieces p a)) q (b-(pieces p a).length) ∧
      (q%8 = 0 → endAt p (pieces p a)%8 = 0) := by
  by_cases aligned : q%8 = 0
  · obtain ⟨a,hit,le⟩ := matchAt ok aligned
    obtain ⟨used,len,e⟩ := member hit
    exact ⟨a,used,len,tied le (e.trans aligned.symm) _,fun _ => e⟩
  exact ⟨.direct,direct _,Nat.zero_le _,ok,fun old => False.elim (aligned old)⟩

end RCompress.Deflate.Splice.Align
