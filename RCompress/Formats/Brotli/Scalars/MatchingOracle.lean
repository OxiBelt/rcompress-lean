import RCompress.Formats.Brotli.Scalars.ParameterInference

namespace RCompress.Brotli.Scalars

/-- Reference deliberately tries every parameter using the old
    arithmetic interpreter. It knows neither phases nor periods. -/
def brute (every : Bool) (xs ys : Bytes) :=
  (List.range 65536).filter (fun i => applyUnits (.shift i) every xs == ys)

theorem oracle (every : Bool) (xs ys : Bytes) :
    expand (inferShift every xs ys) = brute every xs ys := by
  have sorted : (expand (inferShift every xs ys)).Pairwise (· < ·) ∧
      (expand (inferShift every xs ys)).Nodup := by
    cases found : inferShift every xs ys with
    | none => exact ⟨.nil,.nil⟩
    | some s =>
      rw [expand,(solved.mp found).2.2]
      exact ordered (options _) _
  have original : (brute every xs ys).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  apply List.Perm.eq_of_pairwise (fun x y _ _ h k => by omega) sorted.1 original
  apply (List.perm_ext_iff_of_nodup sorted.2 (List.nodup_range.filter _)).mpr
  intro i
  rw [List.mem_filter,List.mem_range,beq_iff_eq]
  constructor
  · intro h
    have hi := safe h
    exact ⟨hi,(membership every xs ys ⟨i,hi⟩).mp h⟩
  · rintro ⟨hi,eq⟩
    exact (membership every xs ys ⟨i,hi⟩).mpr eq

theorem failure (every : Bool) (xs ys : Bytes) :
    inferShift every xs ys = none ↔
      ¬ ∃ p : Parameter, applyUnits (.shift p.val) every xs = ys := by
  constructor
  · rintro miss ⟨p,h⟩
    rw [← membership,miss] at h
    contradiction
  · intro h
    cases hit : inferShift every xs ys with
    | none => rfl
    | some z =>
      have mem : z.start ∈ expand (inferShift every xs ys) := by
        rw [hit];exact (nonempty hit).2
      exact (h ⟨⟨z.start,safe mem⟩,(membership ..).mp mem⟩).elim

end RCompress.Brotli.Scalars
