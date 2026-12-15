import RCompress.Cost.ColdLimit

namespace RCompress.Deflate.Describe.Number.Cache
open Joint

def second (r s d n : Nat) :=
  decide (138 < n ∧ ¬skip (repeated r s 7 d) n)

def endpoint (r s d n : Nat) : Pair :=
  let first := ask r s d n 0
  let extra :=
    if n < 11 then none
    else if n ≤ 138 then some (min (first.getD 14) 14)
    else if second r s d n then ask r s d n 7
    else some (height n * 14)
  ⟨n,first,extra⟩

theorem exact (r s d n : Nat) : endpoint r s d n = record r s d n := by
  rw [endpoint,record]
  by_cases few : n < 11
  · rw [ite_eq_left few,ite_eq_left few]
  · rw [ite_eq_right few,ite_eq_right few]
    split
    next small => rw [from_cold _ _ _ (by omega) small]
    next large =>
      split
      next => rfl
      next no =>
        have active : Range (repeated r s 7 d) 0 n := ⟨rfl,show 0 < 7 by decide,by omega⟩
        have final : skip (repeated r s 7 d) n := by
          simp only [second,decide_eq_true_eq] at no
          exact Classical.byContradiction (fun h => no ⟨by omega,h⟩)
        have fee : ask r s d n 7 = some (height n * 14) := by
          rw [ask,Cut.rate_eq,no_work active final]
          rfl
        rw [fee]

theorem replay_fast (r s d n : Nat) {l : Nat} (cap : l ≤ 7) :
    (endpoint r s d n).read l = ask r s d n l := by rw [exact,replay _ _ _ _ cap]

theorem exception {r s d n : Nat} (more : second r s d n = true) :
    138 < n ∧ 1 ≤ n%138 ∧ n%138 ≤ 31 ∧
      (n%138 = 31 → d = 1 ∧ s = 1) := by
  simp only [second,decide_eq_true_eq,skip,Separate,Joint.repeated] at more
  simp at more
  omega

end RCompress.Deflate.Describe.Number.Cache
