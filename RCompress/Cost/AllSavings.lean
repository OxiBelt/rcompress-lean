import RCompress.Core.BudgetFront

namespace RCompress.SeriesCost.Events

theorem every {es : List Drop} (sorted : Ordered es)
    (unique : (es.map Drop.peak).Nodup) {stop : Nat}
    (live : ∀ e ∈ es, e.peak < stop) (m base : Nat) :
    (walk m base stop es).length = es.length + 1 := by
  induction es generalizing stop base with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp unique
    obtain ⟨head,order⟩ := List.pairwise_cons.mp sorted
    have next : ∀ a ∈ es, a.peak < e.peak := by
      intro a here
      exact Nat.lt_of_le_of_ne (head a here) (fun eq => no (List.mem_map.mpr ⟨a,here,eq⟩))
    simp only [walk,live e List.mem_cons_self,↓reduceIte,List.length_cons,ih order tail next]

theorem all_savings {s : Summary} (real : Positive s.low s.events)
    (unique : (s.events.map Drop.peak).Nodup) :
    (sweep s).length = s.events.length + 1 := by
  have eq : s.events.filter (natural s.low) = s.events :=
    List.filter_eq_self.mpr (fun e h => decide_eq_true (real e h))
  have perm : (arrange s).Perm s.events := by
    rw [arrange,eq]
    exact List.mergeSort_perm ..
  rw [sweep,every (descending s) ((perm.map Drop.peak).symm.nodup unique)
    (fun e h => (below s).2 e (perm.mem_iff.mp h)),perm.length_eq]

end RCompress.SeriesCost.Events
