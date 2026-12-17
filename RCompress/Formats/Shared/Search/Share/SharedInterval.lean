import RCompress.Formats.Shared.Search.Share.SoleReentry

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

namespace Pricing

theorem cold (w : Nat) (xs : List RowLoad) : surplus w xs 0 = 0 := by
  unfold surplus amount
  simp [advantage,Length.zeroColumn]

def Gap (w : Nat) (xs : List RowLoad) :=
  ∃ a b c, a < b ∧ b < c ∧ demanded w xs a ∧ ¬demanded w xs b ∧ demanded w xs c

theorem near {w a b c : Nat} {xs : List RowLoad}
    (left : a < b) (right : b < c) (before : demanded w xs a) (pause : ¬ demanded w xs b)
    (after : demanded w xs c) :
    a = 1 ∧ b = 2 ∧ w = 2 ∧ surplus w xs b = w ∧ RowLoad.mk 1 1 ∈ xs := by
  have nonzero : a ≠ 0 := by rintro rfl;simp [demanded,cold] at before
  obtain ⟨eq,mid,tie,unit,_⟩ := onlyReturn (by omega) (by omega) pause after
  exact ⟨by omega,mid,eq,tie,unit⟩

theorem gap_iff {w : Nat} {xs : List RowLoad} :
    Gap w xs ↔ w = 2 ∧ demanded 2 xs 1 ∧ surplus 2 xs 2 = 2 ∧ RowLoad.mk 1 1 ∈ xs := by
  constructor
  · rintro ⟨a,b,c,lo,hi,onA,offB,onC⟩
    obtain ⟨rfl,rfl,rfl,tie,mem⟩ := near lo hi onA offB onC
    exact ⟨rfl,onA,tie,mem⟩
  · rintro ⟨rfl,beginning,tie,mem⟩
    have q := included 2 3 mem
    refine ⟨1,2,3,by decide,by decide,beginning,by simp [demanded,tie],?_⟩
    exact Nat.lt_of_lt_of_le (by decide +kernel : 2 < amount 2 3 ⟨1,1⟩) q

theorem continuous {w a b c : Nat} {xs : List RowLoad}
    (ordinary : w ≠ 2) (left : a ≤ b) (right : b ≤ c)
    (first : demanded w xs a) (last : demanded w xs c) : demanded w xs b := by
  by_cases same : a = b
  · exact same ▸ first
  by_cases same' : b = c
  · exact same'.symm ▸ last
  by_cases yes : demanded w xs b
  · exact yes
  have h := near (by omega : a < b) (by omega : b < c) first yes last
  exact (ordinary h.2.2.1).elim

theorem noRecovery {w k r : Nat} {xs : List RowLoad}
    (several : 2 ≤ k) (later : k ≤ r) (below : surplus w xs k < w) :
    surplus w xs r ≤ surplus w xs k := by
  apply Nat.le_of_not_gt
  intro rise
  obtain ⟨a,_,low,up⟩ := oneRose rise
  have eq := (limited later several (by omega) up).2.2.2
  omega

end Pricing

end RCompress.Shared.Search.Share
