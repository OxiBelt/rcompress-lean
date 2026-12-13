import RCompress.Core.Rolling

namespace RCompress.RMQ.Plan

def skip (p : Plan) (j : Nat) := if p.aligned j then 0 else p.group - j%p.group

def front (p : Plan) (j n : Nat) := min n (p.skip j)
def groups (p : Plan) (j n : Nat) := (n - p.front j n)/p.group
def back (p : Plan) (j n : Nat) := (n - p.front j n)%p.group
def reads (p : Plan) (j n : Nat) := p.front j n + p.groups j n + p.back j n

theorem skip_small (p : Plan) (j : Nat) : p.skip j < p.group := by
  have := p.positive
  rw [skip]
  split
  · assumption
  next h => unfold aligned at h;omega

theorem skip_ok (p : Plan) (j : Nat) : p.aligned (j+p.skip j) := by
  rw [skip]
  split
  next yes => simpa
  next =>
    unfold aligned
    have le := Nat.mod_lt j p.positive
    have h : j + (p.group-j%p.group) = p.group * (j/p.group+1) := by
      rw [Nat.mul_succ];have := Nat.div_add_mod j p.group;omega
    rw [h,Nat.mul_mod_right]

theorem ready (p : Plan) (j n : Nat) (uses : 0 < p.groups j n) :
    p.aligned (j+p.front j n) := by
  by_cases lt : n ≤ p.skip j
  · simp [groups,front,lt] at uses
  rw [front,Nat.min_eq_right (by omega)]
  exact p.skip_ok j

theorem parts (p : Plan) (j n : Nat) :
    p.front j n + p.group * p.groups j n + p.back j n = n := by
  have := Nat.div_add_mod (n-p.front j n) p.group
  have le : p.front j n ≤ n := Nat.min_le_left ..
  unfold groups back;omega

theorem saving (p : Plan) (j n : Nat) :
    p.reads j n + (p.group-1) * p.groups j n = n := by
  have := p.parts j n
  rw [reads,Nat.sub_mul,Nat.one_mul]
  have := Nat.mul_le_mul_right (p.groups j n) p.positive
  rw [Nat.one_mul] at this
  omega

theorem bound (p : Plan) (j n : Nat) :
    p.reads j n ≤ min n (2*(p.group-1)+n/p.group) := by
  have a : p.front j n ≤ p.skip j := Nat.min_le_right ..
  have b := p.skip_small j
  have c : p.back j n < p.group := Nat.mod_lt _ p.positive
  have d : p.groups j n ≤ n/p.group := Nat.div_le_div_right (Nat.sub_le ..)
  have e := p.saving j n
  unfold reads at e ⊢
  omega

end RCompress.RMQ.Plan
