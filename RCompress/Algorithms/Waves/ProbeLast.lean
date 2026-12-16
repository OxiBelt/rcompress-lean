import RCompress.Algorithms.Waves.ProbeTranscript

namespace RCompress.LZ.Wave.Joint.Probe

def LastNew {α : Type} (xs : List α) (j : α) :=
  ∃ pre post, xs = pre ++ j::post ∧ j ∉ pre ∧ xs ⊆ j::pre

theorem last_new {α : Type} [DecidableEq α] {xs : List α} (nonempty : xs ≠ []) :
    ∃ j, LastNew xs j := by
  have aux : ∀ ys : List α, ys.reverse ≠ [] → ∃ j, LastNew ys.reverse j := by
    intro ys
    induction ys with
    | nil => simp
    | cons i ys ih =>
      rw [List.reverse_cons]
      intro _
      by_cases earlier : i ∈ ys.reverse
      · obtain ⟨j,pre,post,eq,fresh,all⟩ := ih (List.ne_nil_of_mem earlier)
        refine ⟨j,pre,post++[i],?_,fresh,?_⟩
        · rw [eq,List.append_assoc,List.cons_append]
        · intro z hit
          rcases List.mem_append.mp hit with old|last
          · exact all old
          · obtain rfl := List.mem_singleton.mp last
            exact all earlier
      · refine ⟨i,ys.reverse,[],rfl,earlier,?_⟩
        intro z hit
        simpa [or_comm] using hit
  simpa using aux xs.reverse (by simpa using nonempty)

variable {n : Nat} {x y : Input n} {t : Tree n}

theorem shared (j : Key n) (last : LastNew (t.path x) j)
    (agree : ∀ k, k ≠ j → x k = y k) : t.path x ⊆ t.path y := by
  obtain ⟨pre,post,eq,fresh,all⟩ := last
  have starts : Agrees pre x y := by
    intro k seen
    exact agree k (by rintro rfl;contradiction)
  obtain ⟨more,path⟩ := Tree.before eq starts
  rw [path]
  intro i hit
  rcases List.mem_cons.mp (all hit) with rfl|old
  · exact List.mem_append.mpr (.inr List.mem_cons_self)
  · exact List.mem_append.mpr (.inl old)

end RCompress.LZ.Wave.Joint.Probe
