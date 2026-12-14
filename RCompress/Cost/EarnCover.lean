import RCompress.Cost.EarnExact

namespace RCompress.Deflate.Splice.EditBudget
open Wire

variable {p cap : Nat} {orig : Bytes} {xs ps qs : List Piece} {h : Bits} {take : Bool}

def amount (xs ps : List Piece) := (Align.commit (xs++ps)).length

structure Legal (xs : List Piece) (cap : Nat) (ps : List Piece) : Prop where
  blocks : Parts .complete ps []
  fits : ps.length ≤ cap
  aligned : Align.endAt 0 (xs++ps)%8 = 0

theorem accept (loc : Patch.Located orig xs h)
    (ok : choice (Align.endAt 0 xs) cap h take = some ps) : Legal xs cap ps := by
  have hit := Patch.safe loc ok
  exact ⟨hit.blocks,hit.limit,hit.boundary⟩

theorem atMost (p cap : Nat) (h : Bits) (take : Bool) : budget p cap h take ≤ 2 := by
  by_cases pos : 0 < gain p cap h
  · rw [budget,first pos]
    cases take <;> simp [useExtra,pos]
  · simp [budget,useExtra,pos,needed]
    split <;> omega

theorem better (loc : Patch.Located orig xs h) (live : 0 < cap)
    (ok : choice (Align.endAt 0 xs) cap h true = some qs) (old : Legal xs cap ps) :
    amount xs qs ≤ amount xs ps := by
  have n := length old.aligned rfl
  have a := old.aligned
  rw [Align.append] at a
  have low := (best live).2 old.blocks old.fits a
  have size := bytes loc live ok
  simp only [↓reduceIte,minBytes] at size
  unfold amount;omega

theorem cover (loc : Patch.Located orig xs h) (live : 0 < cap) (old : Legal xs cap ps) :
    ∃ take qs, choice (Align.endAt 0 xs) cap h take = some qs ∧
      budget (Align.endAt 0 xs) cap h take ≤ actual orig xs ps ∧ amount xs qs ≤ amount xs ps := by
  by_cases short : actual orig xs ps = 1
  · have permit : Patch.Permitted orig xs cap 1 ps :=
      ⟨old.blocks,old.fits,old.aligned,Nat.le_of_eq short⟩
    have le := minimum loc permit
    have fee : budget (Align.endAt 0 xs) cap h false = 1 := by
      simp only [budget,useExtra,Bool.false_and,Bool.toNat_false,Nat.add_zero]
      unfold needed at *
      split at le <;> split <;> omega
    obtain ⟨_,hit,cost⟩ := Patch.realize loc permit
    exact ⟨false,_,by rwa [choice,fee],by omega,cost⟩
  · have forced := List.length_pos_iff.mpr (List.ne_nil_of_mem (Patch.flagged loc old.aligned))
    obtain ⟨qs,hit⟩ := options live (Align.endAt 0 xs) h true
    exact ⟨true,qs,hit,Nat.le_trans (atMost ..) (by unfold actual at short ⊢;omega),
      better loc live hit old⟩

theorem sum (loc : Patch.Located orig xs h) (live : 0 < cap)
    (base : choice (Align.endAt 0 xs) cap h false = some ps)
    (other : choice (Align.endAt 0 xs) cap h take = some qs) :
    amount xs qs + (if take then gain (Align.endAt 0 xs) cap h else 0) = amount xs ps := by
  have a := bytes loc live base
  have b := bytes loc live other
  simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero] at a
  exact b.trans a.symm

end RCompress.Deflate.Splice.EditBudget
