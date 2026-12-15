import RCompress.Cost.RepeatTradeBounds

namespace RCompress.Deflate.Describe.Number.Test
open RCompress.Deflate.Dynamic (Metadata)

def favors17 : Metadata := ⟨257,1,[3,5,0,0,1,2,4,5],by decide +kernel⟩
def favors16 : Metadata := ⟨257,1,[2,4,0,0,1,3,4],by decide +kernel⟩

theorem complete_books :
    favors17.valid .complete ∧ favors16.valid .complete ∧
    shortWins (prices favors17) 0 ∧ ¬shortWins (prices favors16) 0 := by
  unfold Metadata.valid shortWins
  decide +kernel

theorem tight17 (c : Counts) (ok : Legal (prices favors17) 0 false 34 c)
    (best : bill (prices favors17) 0 c ≤ 28) :
    c = ⟨0,4,1,0⟩ := by
  have a : prices favors17 0 = 0 := by decide +kernel
  have b : prices favors17 16 = 3 := by decide +kernel
  have e : prices favors17 17 = 5 := by decide +kernel
  have d : prices favors17 18 = 0 := by decide +kernel
  cases c with
  | mk i r s t =>
    simp only [Legal,bill,a,b,e,d,Counts.least,Counts.most,Bool.false_eq_true] at ok best
    have zero : i = 0 := by omega
    have last : t = 0 := by omega
    have present : 0 < s := by rcases ok.2.2.1 with bad|bad|yes <;> first | contradiction | omega
    have cases : s = 1 ∨ s = 2 ∨ s = 3 := by omega
    have one : s = 1 := by rcases cases with h|h|h <;> omega
    have four : r = 4 := by omega
    rw [zero,last,one,four]

theorem tight16 (c : Counts) (ok : Legal (prices favors16) 0 false 30 c)
    (best : bill (prices favors16) 0 c ≤ 21) :
    c = ⟨0,0,3,0⟩ := by
  have a : prices favors16 0 = 0 := by decide +kernel
  have b : prices favors16 16 = 2 := by decide +kernel
  have e : prices favors16 17 = 4 := by decide +kernel
  have d : prices favors16 18 = 0 := by decide +kernel
  cases c with
  | mk i r s t =>
    simp only [Legal,bill,a,b,e,d,Counts.least,Counts.most,Bool.false_eq_true] at ok best
    have zero : i = 0 := by omega
    have last : t = 0 := by omega
    have present : 0 < s := by rcases ok.2.2.1 with bad|bad|yes <;> first | contradiction | omega
    have cases : s = 1 ∨ s = 2 ∨ s = 3 := by omega
    have three : s = 3 := by rcases cases with h|h|h <;> omega
    have none : r = 0 := by omega
    rw [zero,last,three,none]

theorem attainment :
    Legal (prices favors17) 0 false 34 ⟨0,4,1,0⟩ ∧
    bill (prices favors17) 0 ⟨0,4,1,0⟩ = 28 ∧
    Legal (prices favors16) 0 false 30 ⟨0,0,3,0⟩ ∧
    bill (prices favors16) 0 ⟨0,0,3,0⟩ = 21 := by
  decide +kernel

theorem minimum_lengths :
    Legal (prices favors16) 0 false 12 ⟨0,0,4,0⟩ ∧
    ¬Legal (prices favors16) 0 false 12 ⟨0,5,1,0⟩ ∧
    toPrior 12 ⟨0,0,4,0⟩ = ⟨0,3,1,0⟩ := by decide +kernel

end RCompress.Deflate.Describe.Number.Test
