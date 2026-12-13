import RCompress.Core.SeenKeys
import RCompress.Cost.RangeCost

namespace RCompress.RMQ

/-- A hit replaces B singleton comparisons by one.
    A miss reduces B scores and compares the result once. -/
def compares (p : Plan) (x : Events) (misses : Nat) :=
  x.loads + (p.group-1)*misses

def reads (p : Plan) (x : Events) (misses : Nat) :=
  x.loads + p.group*misses

variable {p : Plan} {x : Events} {misses n top : Nat}

theorem score (exact : Events.Exact p n x) (le : misses ≤ x.cached) :
    compares p x misses + (p.group-1)*(x.cached-misses) = n := by
  rw [compares,Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le le]
  exact exact.1

theorem scalar (exact : Events.Exact p n x) (le : misses ≤ x.cached) :
    compares p x misses ≤ n :=
  (score exact le) ▸ Nat.le_add_right _ _

theorem traffic (p : Plan) (x : Events) (misses : Nat) :
    reads p x misses = compares p x misses + misses := by
  rw [reads,compares,Nat.sub_mul,Nat.one_mul]
  have := Nat.mul_le_mul_right misses p.positive
  rw [Nat.one_mul] at this;omega

theorem cheaper (exact : Events.Exact p n x) (le : misses ≤ x.cached) :
    compares p x misses + x.cached ≤ n ↔ x.cached ≤ (p.group-1)*(x.cached-misses) := by
  have := score exact le
  omega

theorem carry (le : misses ≤ (top+1)/p.group) :
    (p.group-1)*misses ≤ p.merges (top+1) := by
  rw [Plan.merges_eq]
  apply Nat.le_trans (Nat.mul_le_mul_left _ le)
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm]
  exact Nat.sub_le_sub_right (Nat.div_mul_le_self _ _) _

theorem rolling (p : Plan) (x : Events) (le : misses ≤ (top+1)/p.group) :
    compares p x misses ≤ x.loads + p.merges (top+1) ∧ misses ≤ p.writes (top+1) := by
  refine ⟨Nat.add_le_add_left (carry le) _,?_⟩
  rw [Plan.writes_eq]
  rw [Nat.succ_div] at le
  split at le <;> omega

theorem live_bill {a : Bank} {f : Values} {start : Nat} {ids : List Nat}
    (o : Ledger p a f start top ids) (exact : Events.Exact p n x) (le : ids.length ≤ x.cached) :
    compares p x ids.length ≤ min n (x.loads + p.merges (top+1)) ∧
    reads p x ids.length ≤ n + ids.length ∧ ids.length ≤ p.writes (top+1) := by
  have small := scalar exact le
  obtain ⟨score,bound⟩ := rolling p x o.bound
  rw [traffic]
  exact ⟨Nat.le_min.mpr ⟨small,score⟩,Nat.add_le_add_right small _,bound⟩

/-- Width two cannot reduce comparisons when each guard counts as one. -/
theorem two (w : p.group = 2) (exact : Events.Exact p n x) (le : misses ≤ x.cached) :
    compares p x misses + x.cached = n + misses := by
  have eq := score exact le
  rw [w] at eq
  omega

end RCompress.RMQ
