import RCompress.Algorithms.Waves.ProbeMinimum

namespace RCompress.LZ.Wave.Joint.Probe
variable {n : Nat} {x : Input n} {qs : List (Key n)}

def headerFirst (x : Input n) :=
  if x none then none :: edges n else [none]

def edgeFirst (x : Input n) :=
  if quiet x then edges n else edges n ++ [none]

def loss (h a : Nat) (x : Input n) (qs : List (Key n)) :=
  cost h a qs - lower h a x

theorem header_valid (x : Input n) : Certificate x (headerFirst x) := by
  rw [check,headerFirst]
  split
  · exact .inr ⟨fun i => List.mem_cons_of_mem _ (edge_mem i),.inl List.mem_cons_self⟩
  next no => exact .inl ⟨List.mem_cons_self,Bool.eq_false_iff.mpr no⟩

theorem edge_valid (x : Input n) : Certificate x (edgeFirst x) := by
  rw [check,edgeFirst]
  split
  next yes => exact .inr ⟨edge_mem,.inr (quiet_iff.mp yes)⟩
  next => exact .inr ⟨fun i => List.mem_append.mpr (.inl (edge_mem i)),.inl (by simp)⟩

theorem charged (h a : Nat) (seen : none ∈ qs) (all : All qs) :
    cost h a qs = h+n*a := by rw [complete h a all,ite_eq_left seen]

theorem bill (h a n : Nat) : cost h a (edges n ++ [none]) = h+n*a :=
  charged h a (by simp) (fun i => List.mem_append.mpr (.inl (edge_mem i)))

theorem header_upper (h a : Nat) (x : Input n) : loss h a x (headerFirst x) ≤ h := by
  cases flag : x none <;> cases quietCase : quiet x <;>
    simp [loss,lower,headerFirst,flag,quietCase,only_header,both] <;> omega

theorem edge_upper (h a : Nat) (x : Input n) : loss h a x (edgeFirst x) ≤ n*a := by
  cases flag : x none <;> cases quietCase : quiet x <;>
    simp [loss,lower,edgeFirst,flag,quietCase,only_edges,bill] <;> omega

theorem pay_header (h a : Nat) (seen : none ∈ qs) (all : All qs)
    (on : x none) (silent : Quiet x) : loss h a x qs = h := by
  rw [loss,charged h a seen all,lower,ite_eq_left on,ite_eq_left (quiet_iff.mpr silent)]
  omega

theorem pay_edges (h a : Nat) (seen : none ∈ qs) (all : All qs)
    (off : x none = false) (yes : ¬Quiet x) : loss h a x qs = n*a := by
  rw [loss,charged h a seen all,lower,off,ite_eq_right Bool.false_ne_true,
    ite_eq_right (mt quiet_iff.mp yes)]
  omega

end RCompress.LZ.Wave.Joint.Probe
