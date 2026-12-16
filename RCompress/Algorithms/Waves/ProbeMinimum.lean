import RCompress.Algorithms.Waves.ProbeCertificates

namespace RCompress.LZ.Wave.Joint.Probe
variable {n : Nat} {x : Input n} {qs : List (Key n)} (h a : Nat)

/-- One charge per distinct inspected key. A repeated inspection can use the cached bit. -/
def cost (h a : Nat) (qs : List (Key n)) :=
  (if none ∈ qs then h else 0) + ((edges n).filter qs.contains).length*a

theorem complete (all : All qs) :
    cost h a qs = (if none ∈ qs then h else 0) + n*a := by
  have keep : ∀ i ∈ edges n, qs.contains i := by
    intro i seen
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp seen
    exact List.contains_iff_mem.mpr (all j)
  rw [cost,List.filter_eq_self.mpr keep]
  simp [edges]

theorem only_header (n : Nat) : cost h a ([none] : List (Key n)) = h := by
  have reject : ∀ i ∈ edges n, ¬([none] : List (Key n)).contains i := by
    intro i hit
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hit
    simp
  rw [cost,List.filter_eq_nil_iff.mpr reject];simp

theorem only_edges (n : Nat) : cost h a (edges n) = n*a := by
  rw [complete h a (fun i => edge_mem i),ite_eq_right (header n),Nat.zero_add]

theorem both (n : Nat) : cost h a (none :: edges n) = h+n*a := by
  rw [complete h a (fun i => List.mem_cons_of_mem _ (edge_mem i)),ite_eq_left List.mem_cons_self]

def lower (h a : Nat) (x : Input n) :=
  if x none then if quiet x then n*a else h+n*a
  else if quiet x then min h (n*a) else h

def oracle (h a : Nat) (x : Input n) :=
  if x none then if quiet x then edges n else none::edges n
  else if quiet x && n*a ≤ h then edges n else [none]

theorem lower_bound (cert : Certificate x qs) : lower h a x ≤ cost h a qs := by
  rcases check.mp cert with ⟨seen,no⟩ | ⟨all,seen|silent⟩
  · rw [cost,ite_eq_left seen,lower,no]
    simp only [Bool.false_eq_true,ite_false]
    split <;> omega
  · rw [complete h a all,ite_eq_left seen,lower]
    split <;> split <;> omega
  · rw [complete h a all,lower,ite_eq_left (quiet_iff.mpr silent)]
    simp only [quiet_iff.mpr silent,ite_true]
    split <;> omega

theorem attained (x : Input n) :
    Certificate x (oracle h a x) ∧ cost h a (oracle h a x) = lower h a x := by
  have all : All (edges n) := edge_mem
  have full : All (none :: edges n) := fun i => List.mem_cons_of_mem _ (edge_mem i)
  rw [check,oracle,lower]
  cases b : x none <;> cases c : quiet x <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,Bool.true_and,Bool.false_and,
      decide_eq_true_eq,only_header,only_edges,both]
  · exact ⟨.inl ⟨List.mem_cons_self,trivial⟩,trivial⟩
  · split
    next le => exact ⟨.inr ⟨all,.inr (quiet_iff.mp c)⟩,(only_edges ..).trans (by omega)⟩
    next le => exact ⟨.inl ⟨List.mem_cons_self,trivial⟩,(only_header ..).trans (by omega)⟩
  · exact ⟨.inr ⟨full,.inl List.mem_cons_self⟩,trivial⟩
  · exact ⟨.inr ⟨all,.inr (quiet_iff.mp c)⟩,trivial⟩

end RCompress.LZ.Wave.Joint.Probe
