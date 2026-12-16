import RCompress.Algorithms.Waves.ProbeCoverage

namespace RCompress.LZ.Wave.Joint.Probe.Oracle
variable {n fuel : Nat} {t u : Tree n} {ks : List (Key n)} {xs : List (Input n)}

theorem budget (ok : ks.Nodup) (made : t ∈ trees fuel ks xs) (x : Input n) :
    (t.path x).Nodup ∧ t.path x ⊆ ks ∧ (t.path x).length ≤ fuel := by
  induction fuel generalizing ks xs t with
  | zero =>
    rw [trees] at made
    split at made
    next =>
      obtain rfl := List.mem_singleton.mp made
      simp [Tree.path]
    next => contradiction
  | succ f ih =>
    rw [trees] at made
    split at made
    next =>
      obtain rfl := List.mem_singleton.mp made
      simp [Tree.path]
    next =>
      obtain ⟨j,seen,mem⟩ := List.mem_flatMap.mp made
      obtain ⟨l,ml,hit⟩ := List.mem_flatMap.mp mem
      obtain ⟨r,mr,rfl⟩ := List.mem_map.mp hit
      have branchOK :
          (if x j then r else l) ∈ trees f (ks.erase j) (branch xs j (x j)) := by
        cases x j
        · exact ml
        · exact mr
      obtain ⟨nd,sub,lt⟩ := ih (ok.erase j) branchOK
      rw [join,Tree.path,List.nodup_cons,List.length_cons]
      refine ⟨⟨fun h => ?_,nd⟩,?_,Nat.succ_le_succ lt⟩
      · exact (List.Nodup.not_mem_erase ok) (sub h)
      · intro a member
        rcases List.mem_cons.mp member with rfl|other
        · exact seen
        · exact List.mem_of_mem_erase (sub other)

theorem bounded (mem : t ∈ library n) (x : Input n) :
    (t.path x).Nodup ∧ (t.path x).length ≤ n+1 := by
  have ok : (keys n).Nodup := by
    refine List.nodup_cons.mpr ⟨header _,?_⟩
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun diff eq => diff (Option.some.inj eq)) (List.nodup_finRange _)
  have valid := budget ok mem x
  exact ⟨valid.1,valid.2.2⟩

theorem monotone (h a : Nat) {qs vs : List (Key n)} (sub : qs ⊆ vs) :
    cost h a qs ≤ cost h a vs := by
  have len (ks : List (Key n)) :
      (ks.filter qs.contains).length ≤ (ks.filter vs.contains).length := by
    induction ks with
    | nil => exact Nat.le_refl _
    | cons j js ih =>
      by_cases yes : j ∈ qs
      · simpa [yes,sub yes]
      · rw [List.filter_cons,List.filter_cons]
        simp only [List.contains_iff_mem,ite_eq_right yes]
        split
        · rw [List.length_cons];omega
        · exact ih
  apply Nat.add_le_add _ (Nat.mul_le_mul_right _ (len _))
  split
  next mem => rw [ite_eq_left (sub mem)];exact Nat.le_refl _
  next => exact Nat.zero_le _

theorem saves (ok : t.Exact) :
    ∃ u ∈ library n, ∀ h a x, Regret h a u x ≤ Regret h a t x := by
  obtain ⟨u,seen,low⟩ := complete ok
  exact ⟨u,seen,fun h a x => Nat.sub_le_sub_right (monotone h a (low x)) _⟩

end RCompress.LZ.Wave.Joint.Probe.Oracle
