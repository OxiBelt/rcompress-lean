import RCompress.Algorithms.Waves.PreferenceTable

namespace RCompress.LZ.Wave.Preference
variable {α : Type}

theorem recover {xs ys : List α} {accept : α → Bool} (sub : ys.Sublist xs) (uniq : xs.Nodup)
    (test : ∀ x ∈ xs, accept x ↔ x ∈ ys) : xs.filter accept = ys := by
  induction sub with
  | slnil => rfl
  | cons x tail ih =>
    obtain ⟨denied,rest⟩ := List.nodup_cons.mp uniq
    rw [List.filter_cons_of_neg (fun h => denied (tail.mem ((test x List.mem_cons_self).mp h)))]
    exact ih rest (fun _ here => test _ (List.mem_cons_of_mem _ here))
  | cons_cons x tail ih =>
    obtain ⟨denied,rest⟩ := List.nodup_cons.mp uniq
    rw [List.filter_cons_of_pos ((test x List.mem_cons_self).mpr List.mem_cons_self)]
    apply congrArg (x::·)
    apply ih rest
    intro y here
    have ne : y ≠ x := fun eq => denied (eq ▸ here)
    exact (test y (List.mem_cons_of_mem _ here)).trans (by simp [ne])

theorem unique_tickets (xs : List α) : xs.zipIdx.reverse.Nodup := by
  have h : (xs.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' ..
  apply List.pairwise_reverse.mpr
  exact List.Pairwise.imp (fun {_ _} ne eq => ne (congrArg Prod.snd eq.symm))
    (List.pairwise_map.mp h)

namespace Key

variable {g : Preference α} (k : Key g)

def inside (t : Bins (Ticket α)) (x : Ticket α) :=
  (read t (k.code x.1)).any fun y => y.2 == x.2

theorem kept {xs : List α} {x : Ticket α} (hit : x ∈ xs.zipIdx) :
    k.inside (k.tag.bins xs.zipIdx) x ↔ x ∈ g.tagged.prune xs.zipIdx := by
  rw [inside,List.any_eq_true]
  constructor
  · rintro ⟨y,mem,eq⟩
    rw [project] at mem
    have ok := (k.tag.mem.mp mem).1
    have equal := input ((g.tagged.basic _).valid _ ok) hit (beq_iff_eq.mp eq)
    exact equal ▸ ok
  · intro seen
    exact ⟨x,(k.tag.locate _ x).mpr seen,by simp⟩

theorem restore (xs : List α) :
    xs.zipIdx.reverse.filter (k.inside (k.tag.bins xs.zipIdx)) = g.tagged.prune xs.zipIdx :=
  recover (g.tagged.scan_order _) (unique_tickets xs) (fun _ h => k.kept (List.mem_reverse.mp h))

end Key
end RCompress.LZ.Wave.Preference
