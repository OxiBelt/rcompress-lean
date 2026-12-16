import RCompress.Algorithms.Waves.ProbeLast

namespace RCompress.LZ.Wave.Joint.Probe
variable {n : Nat} {t : Tree n}

def blank (n : Nat) : Input n := fun _ => false
def lone (i : Key n) : Input n := fun j => decide (j = i)

theorem Tree.cross (t : Tree n) (i : Key n) (base : Input n)
    (mem : i ∈ t.path base) {x : Input n} (outside : ∀ j, j ≠ i → x j = base j) :
    i ∈ t.path x := by
  apply Classical.byContradiction
  intro miss
  have same : Agrees (t.path x) x base := by
    intro j seen
    exact outside j (by rintro rfl;contradiction)
  exact miss ((Tree.transcript same).1 ▸ mem)

theorem challenge (h a : Nat) (correct : t.Exact) (pos : 0 < n) :
    ∃ i : Key n, min h (n*a) ≤ loss h a (lone i) (t.path (lone i)) := by
  by_cases seen : none ∈ t.path (blank n)
  · let x : Input n := lone none
    have headerSeen : none ∈ t.path x :=
      t.cross none (blank n) seen (by intro j ne;simp [x,lone,blank,ne])
    have each := missing (correct.cert x) (by simp [x,lone])
    refine ⟨none,?_⟩
    change min h (n*a) ≤ loss h a x (t.path x)
    rw [pay_header h a headerSeen each (by simp [x,lone]) (by simp [x,lone,Quiet])]
    exact Nat.min_le_left ..
  · have all := missing (correct.cert (blank n)) (fun a => seen a.1)
    have nonempty := List.ne_nil_of_mem (all ⟨0,pos⟩)
    obtain ⟨j,last⟩ := last_new nonempty
    have mem : j ∈ t.path (blank n) := by
      obtain ⟨_,_,eq,_⟩ := last
      rw [eq];simp
    have contains : t.path (blank n) ⊆ t.path (lone j) :=
      shared j last (by intro u diff;simp [lone,blank,diff])
    cases j with
    | none => contradiction
    | some i =>
      have yes : ¬Quiet (lone (some i)) := fun q => by simpa [lone] using q i
      have read : none ∈ t.path (lone (some i)) := by
        apply Classical.byContradiction
        exact fun no => yes (unpaid (correct.cert _) no)
      refine ⟨some i,?_⟩
      rw [pay_edges h a read (fun z => contains (all z)) (by simp [lone]) yes]
      exact Nat.min_le_right ..

theorem unavoidable (h a : Nat) (correct : t.Exact) :
    ∃ x, min h (n*a) ≤ loss h a x (t.path x) := by
  by_cases zero : n = 0
  · exact ⟨blank n,by simp [zero]⟩
  obtain ⟨i,ok⟩ := challenge h a correct (by omega)
  exact ⟨lone i,ok⟩

end RCompress.LZ.Wave.Joint.Probe
