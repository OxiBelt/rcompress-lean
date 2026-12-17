import RCompress.Algorithms.Reservation.MarkChanges
import RCompress.Algorithms.Reservation.PricePointers
import RCompress.Algorithms.Reservation.ExtendTable

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

def Image (t : Table) (b : Words) :=
  ∀ n, marked b n ↔ ∃ i, i < t.size ∧ fee t i = n

def first := mark #[] 0

theorem startImage : Image seed first := by
  intro n
  rw [first,Marks.change,emptyBits,Bool.false_or,decide_eq_true_eq]
  constructor
  · intro eq
    exact ⟨0,Nat.zero_lt_one,eq⟩
  · rintro ⟨i,inside,eq⟩
    have z : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show i < 1 from inside))
    subst i
    exact eq

variable {t : Table} {b : Words} {a : Answer}

theorem appendImage (image : Image t b) (a : Answer) :
    Image (Plan.append t a) (mark b (a.cost+t.size)) := by
  intro n
  rw [Marks.change,Bool.or_eq_true,decide_eq_true_eq,image]
  constructor
  · rintro (⟨i,lt,eq⟩|last)
    · refine ⟨i,by rw [newer];omega,?_⟩
      rwa [fee,priorRow lt]
    · exact ⟨t.size,by rw [newer];omega,by rw [fee,finalRow];exact last⟩
  · rintro ⟨i,inside,eq⟩
    rw [newer] at inside
    by_cases old : i < t.size
    · rw [fee,priorRow old] at eq
      exact Or.inl ⟨_,old,eq⟩
    · have same : i = t.size := by omega
      rw [same,fee,finalRow] at eq
      exact Or.inr eq

theorem setAt (image : Image t b) {i : Nat} (inside : i < t.size) :
    marked b (fee t i) := (image _).mpr ⟨i,inside,rfl⟩

theorem clear {p : Budget} (ok : Correct p t) (image : Image t b)
    {i n : Nat} (hi : i+1 < t.size) (lt : fee t i < n) (gt : n < fee t (i+1)) :
    marked b n = false := by
  by_cases yes : marked b n
  · obtain ⟨j,hj,eq⟩ := (image _).mp yes
    have pre := (orderIff ok hj (show i < t.size by omega))
    have after := (orderIff ok hi hj)
    omega
  · exact Bool.eq_false_iff.mpr yes

end Marks

end RCompress.LZ.Reservation
