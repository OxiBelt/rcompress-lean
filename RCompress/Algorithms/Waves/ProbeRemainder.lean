import RCompress.Algorithms.Waves.ProbeRankRecursion

namespace RCompress.LZ.Wave.Joint.Probe.Normal.DP
variable {n : Nat} {qs : List (Key n)} {x : Input n} {j : Key n}

def unresolved (qs : List (Key n)) (x : Input n) :=
  (List.finRange n).all fun i => !(x (some i)) || qs.contains (some i)

def pending (xs : List (Input n)) (qs : List (Key n)) := xs.filter (unresolved qs)

theorem unresolved_iff :
    unresolved qs x ↔ ∀ i, x (some i) → some i ∈ qs := by
  simp only [unresolved,List.all_eq_true,List.mem_finRange,forall_const,Bool.or_eq_true,
    Bool.not_eq_true',List.contains_iff_mem]
  constructor
  · intro all i yes
    simpa [yes] using all i
  · intro all i
    cases h : x (some i)
    · exact .inl rfl
    · exact .inr (all _ h)

theorem initial (xs : List (Input n)) : pending xs (edges n) = xs :=
  List.filter_eq_self.mpr (fun _ _ => unresolved_iff.mpr (fun i _ => edge_mem i))

theorem remove (ok : qs.Nodup) (key : j ≠ none) :
    unresolved (qs.erase j) x ↔ unresolved qs x ∧ x j = false := by
  rw [unresolved_iff,unresolved_iff]
  constructor
  · intro all
    refine ⟨fun i hit => List.mem_of_mem_erase (all i hit),?_⟩
    cases j with
    | none => contradiction
    | some i => exact Bool.eq_false_iff.mpr (fun h => (List.Nodup.not_mem_erase ok) (all i h))
  · rintro ⟨all,no⟩ i hit
    have other : some i ≠ j := by rintro rfl;simp [no] at hit
    exact (List.mem_erase_of_ne other).mpr (all i hit)

theorem erase (xs : List (Input n)) (ok : qs.Nodup) (key : j ≠ none) :
    pending xs (qs.erase j) = miss j (pending xs qs) := by
  rw [pending,miss,pending,List.filter_filter]
  apply List.filter_congr
  intro x _
  exact Bool.eq_iff_iff.mpr (by rw [remove ok key,Bool.and_eq_true,Bool.not_eq_true',and_comm])

end RCompress.LZ.Wave.Joint.Probe.Normal.DP
