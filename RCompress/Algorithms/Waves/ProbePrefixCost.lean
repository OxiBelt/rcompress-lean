import RCompress.Algorithms.Waves.ProbePrefix

namespace RCompress.LZ.Wave.Joint.Probe.Normal
variable {n : Nat} {x : Input n} {qs : List (Key n)} (h a : Nat)

theorem distinct (n : Nat) : (edges n).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne eq => ne (Option.some.inj eq)) (List.nodup_finRange _)

theorem counts {ls : List (Key n)} (fit : qs ⊆ edges n) (unique : qs.Nodup)
    (live : ∀ i, some i ∈ ls ↔ some i ∈ qs) :
    ((edges n).filter ls.contains).length = qs.length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((distinct n).filter _) unique).mpr
  intro j
  rw [List.mem_filter,List.contains_iff_mem]
  cases j with
  | none => exact iff_of_false (fun h => header n h.1) (fun h => header n (fit h))
  | some i => simp [edge_mem,live i]

theorem some_only (order : qs.Perm (edges n)) : All qs :=
  fun i => order.mem_iff.mpr (edge_mem i)

theorem no_header (order : qs.Perm (edges n)) : none ∉ qs :=
  fun hit => header n (order.mem_iff.mp hit)

theorem active_cost (order : qs.Perm (edges n)) (off : x none = false) (on : ¬Quiet x) :
    cost h a ((Tree.scan qs).path x) = h+rank x qs*a := by
  have unique := (distinct n).perm order.symm
  have reach := extends_to x qs
  have fit : through x qs ⊆ edges n := fun _ seen => order.mem_iff.mp (reach.subset seen)
  rw [traced off (exists_hit (some_only order) on),cost,ite_eq_left (by simp),
    counts fit (unique.sublist reach) (by simp)]
  rfl

theorem quiet_cost (order : qs.Perm (edges n)) (still : Quiet x) :
    cost h a ((Tree.scan qs).path x) = n*a := by
  have all : ∀ j ∈ qs, x j = false := by
    intro j hit
    cases j with
    | none => exact (no_header order hit).elim
    | some i => exact still i
  rw [Tree.quiet_path all,Probe.complete h a (some_only order),ite_eq_right (no_header order),
    Nat.zero_add]

theorem full_cost (order : qs.Perm (edges n)) (live : x none) (on : ¬Quiet x) :
    cost h a ((Tree.scan qs).path x) = h+n*a := by
  have ok := (Tree.scan_ok (some_only order)).cert x
  apply charged
  · apply Classical.byContradiction
    exact fun no => on (unpaid ok no)
  · exact missing ok (by simp [live])

end RCompress.LZ.Wave.Joint.Probe.Normal
