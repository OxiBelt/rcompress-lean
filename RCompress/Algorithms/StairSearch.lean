import RCompress.Core.StairPart

namespace RCompress.Stair

/-- Inclusive interval with n+1 candidates. Count coefficient
    probes, including those whose lower half wins. -/
def search (d key lo n : Nat) : Nat × Nat :=
  if n = 0 then (lo,0) else
    let h := (n+1)/2
    let found := if key < below (lo+h) d then search d key lo (h-1)
                 else search d key (lo+h) (n-h)
    (found.1,found.2+1)
termination_by n
decreasing_by all_goals omega

def Window (d key lo n : Nat) (answer : Nat × Nat) :=
  lo ≤ answer.1 ∧ answer.1 ≤ lo+n ∧
  below answer.1 d ≤ key ∧ key < below (answer.1+1) d ∧
  2^answer.2 ≤ max 1 (2*n)

theorem half {child n calls : Nat} (pos : 0 < n) (le : 2*child ≤ n)
    (cost : 2^calls ≤ max 1 (2*child)) :
    2^(calls+1) ≤ max 1 (2*n) := by
  rw [Nat.pow_succ];omega

theorem searched (d key lo n : Nat) (low : below lo d ≤ key)
    (high : key < below (lo+n+1) d) : Window d key lo n (search d key lo n) := by
  rw [search]
  split
  next eq => subst n;simp [Window,low,high]
  next ne =>
    let h := (n+1)/2
    have pos : 0 < n := by omega
    dsimp only
    split
    next small =>
      have bound : key < below (lo+(h-1)+1) d := by
        rw [show lo+(h-1)+1 = lo+h by unfold h;omega];exact small
      have hit := searched d key lo (h-1) low bound
      have le : 2*(h-1) ≤ n := by unfold h;omega
      obtain ⟨l,r,x,y,c⟩ := hit
      exact ⟨l,Nat.le_trans r (Nat.add_le_add_left (by omega) _),x,y,half pos le c⟩
    next large =>
      have endAt : lo+h+(n-h) = lo+n := by unfold h;omega
      have start : below (lo+h) d ≤ key := Nat.le_of_not_lt large
      have hit := searched d key (lo+h) (n-h) start (by rw [endAt];exact high)
      have le : 2*(n-h) ≤ n := by unfold h;omega
      obtain ⟨l,r,x,y,c⟩ := hit
      rw [endAt] at r
      exact ⟨Nat.le_trans (Nat.le_add_right ..) l,r,x,y,half pos le c⟩
termination_by n
decreasing_by all_goals omega

def slot (n d key : Nat) := (search d key 0 n).1

theorem valid {n d key : Nat} (fits : key < volume n (d+1)) :
    slot n d key ≤ n ∧ below (slot n d key) d ≤ key ∧
    key < below (slot n d key + 1) d ∧
    (search d key 0 n).2 ≤ (max 1 (2*n)).log2 := by
  have got := searched d key 0 n (by simp) (by rw [Nat.zero_add,topBelow];exact fits)
  obtain ⟨_,r,lo,hi,calls⟩ := got
  rw [Nat.zero_add] at r
  exact ⟨r,lo,hi,(Nat.le_log2 (by omega)).mpr calls⟩

end RCompress.Stair
