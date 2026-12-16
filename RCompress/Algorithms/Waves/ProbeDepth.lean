import RCompress.Algorithms.Waves.ProbeDispatch

namespace RCompress.LZ.Wave.Joint.Probe.Normal.DP
variable {n : Nat}

theorem reads (x : Input n) {qs : List (Key n)} (ok : qs.Nodup) (no : none ∉ qs) :
    let path := (Tree.scan qs).path x
    path.Nodup ∧ path ⊆ none :: qs := by
  induction qs with
  | nil => exact ⟨List.nodup_nil,List.nil_subset _⟩
  | cons j js ih =>
    have ⟨fresh,tail⟩ := List.nodup_cons.mp ok
    simp only [List.mem_cons,not_or] at no
    have ⟨unique,sub⟩ := ih tail no.2
    cases on : x j
    · rw [Tree.scan,Tree.path,on]
      change (j :: (Tree.scan js).path x).Nodup ∧ _
      constructor
      · exact List.nodup_cons.mpr ⟨fun live =>
          (List.mem_cons.mp (sub live)).elim (Ne.symm no.1) fresh,unique⟩
      · intro i mem
        change i ∈ j :: (Tree.scan js).path x at mem
        rcases List.mem_cons.mp mem with rfl|old
        · simp
        · have := sub old
          simp at this ⊢
          exact this.imp_right Or.inr
    · rw [Tree.reached _ _ _ on]
      cases x none <;> simp [no.2,Ne.symm no.1,no.1,fresh,tail,List.cons_subset]

theorem bound (h a : Nat) (xs : List (Input n)) {z : Oracle.Offer n}
    (hit : z ∈ dispatch h a xs) (x : Input n) :
    (z.tree.path x).Nodup ∧ (z.tree.path x).length ≤ n+1 := by
  have seen := ((Oracle.order n).basic (candidatesFor h a xs (fast (xs.filter relevant)))).valid z hit
  have unique : (z.tree.path x).Nodup := by
    rcases List.mem_cons.mp seen with rfl|extra
    · change ((Tree.inspect n).path x).Nodup
      rw [(Tree.header x).1,headerFirst]
      split
      · exact List.nodup_cons.mpr ⟨header _,distinct _⟩
      · simp
    · obtain ⟨v,mem,rfl⟩ := List.mem_map.mp extra
      have perm := ((outcome _).valid _ mem).1
      exact (reads x ((distinct _).perm perm.symm) (no_header perm)).1
  refine ⟨unique,?_⟩
  have len := unique.length_le_of_subset (l₂ := Oracle.keys n) (fun j _ => Oracle.key j)
  simpa [Oracle.keys,edges] using len

end RCompress.LZ.Wave.Joint.Probe.Normal.DP
