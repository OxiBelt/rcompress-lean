import RCompress.Algorithms.Waves.ProbePrefixCost

namespace RCompress.LZ.Wave.Joint.Probe.Normal
variable {n : Nat} {qs : List (Key n)}

def residual (h a : Nat) (x : Input n) :=
  if !(x none) && quiet x then n*a-h else 0

def relevant (x : Input n) := !(x none) && !(quiet x)

def penalty (h a : Nat) (qs : List (Key n)) (x : Input n) :=
  if relevant x then rank x qs*a else residual h a x

theorem agrees_cost (h a : Nat) (order : qs.Perm (edges n)) (x : Input n) :
    Regret h a (Tree.scan qs) x = penalty h a qs x := by
  by_cases silent : Quiet x
  · have no := quiet_iff.mpr silent
    rw [Regret,loss,quiet_cost h a order silent]
    cases flag : x none <;> simp [penalty,residual,relevant,no,lower,flag] <;> omega
  · have yes := Bool.eq_false_iff.mpr (mt quiet_iff.mp silent)
    rw [Regret,loss]
    cases flag : x none
    · rw [active_cost h a order flag silent]
      simp [penalty,relevant,yes,flag,lower]
    · rw [full_cost h a order flag silent]
      simp [penalty,residual,relevant,yes,flag,lower]

theorem maximum (h a : Nat) (order : qs.Perm (edges n)) (x : Input n) :
    Regret h a (Tree.scan qs) x ≤ n*a := by
  rw [agrees_cost h a order x,penalty]
  split
  · have le := bound x qs
    rw [order.length_eq,edges,List.length_map,List.length_finRange] at le
    exact Nat.mul_le_mul_right a le
  · unfold residual
    split <;> omega

theorem disjoint (h a : Nat) (x : Input n) (yes : relevant x) : residual h a x = 0 := by
  simp [relevant] at yes
  simp [residual,yes.2]

end RCompress.LZ.Wave.Joint.Probe.Normal
