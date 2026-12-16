import RCompress.Formats.Brotli.Scalars.UnitAgreement

namespace RCompress.Brotli.Scalars

def width (xs : Bytes) := need (xs.headD 0)

def groups (xs : Bytes) : List Bytes :=
  if xs = [] then []
  else xs.take (width xs) :: groups (xs.drop (width xs))
termination_by xs.length
decreasing_by
  have pos := List.length_pos_iff.mpr (show xs ≠ [] by assumption)
  have step : 0 < width xs := (range _).1
  rw [List.length_drop];omega

/-- Nonempty groups, full except possibly for a truncated last group. -/
inductive Partition : List Bytes → Prop where
  | nil : Partition []
  | cons {p ps} : p ≠ [] → p.length ≤ width p → (p.length < width p → ps = []) →
      Partition ps → Partition (p::ps)

theorem positiveWidth (xs : Bytes) : 0 < width xs := (range _).1

theorem first {xs : Bytes} (ne : xs ≠ []) :
    xs.take (width xs) ≠ [] ∧ width (xs.take (width xs)) = width xs := by
  have pos := positiveWidth xs
  cases xs with
  | nil => contradiction
  | cons x ys =>
    cases h : width (x::ys) with
    | zero => omega
    | succ k => rw [List.take_succ_cons,← h];exact ⟨by simp,rfl⟩

theorem splitCorrect (xs : Bytes) : Partition (groups xs) ∧ (groups xs).flatten = xs := by
  rw [groups]
  split
  next eq => subst xs;exact ⟨.nil,rfl⟩
  next ne =>
    have pos := positiveWidth xs
    obtain ⟨head,same⟩ := first ne
    obtain ⟨shape,tail⟩ := splitCorrect (xs.drop (width xs))
    refine ⟨.cons head (by rw [same,List.length_take];omega) ?_ shape,?_⟩
    · intro short
      rw [same,List.length_take] at short
      rw [List.drop_eq_nil_of_le (by omega),groups,ite_eq_left rfl]
    · rw [List.flatten_cons,tail,List.take_append_drop]
termination_by xs.length
decreasing_by
  have nz := List.length_pos_iff.mpr (show xs ≠ [] by assumption)
  rw [List.length_drop];omega

theorem count (xs : Bytes) : (groups xs).length ≤ xs.length ∧
    xs.length ≤ 4*(groups xs).length := by
  obtain ⟨ok,eq⟩ := splitCorrect xs
  suffices ∀ ps, Partition ps → ps.length ≤ ps.flatten.length ∧
      ps.flatten.length ≤ 4*ps.length by
    have h := this _ ok
    rwa [eq] at h
  intro ps valid
  induction valid with
  | nil => simp
  | @cons p ps ne cap _ _ ih =>
    have := List.length_pos_iff.mpr ne
    have bound : width p ≤ 4 := (range _).2
    rw [List.length_cons,List.flatten_cons,List.length_append]
    omega

end RCompress.Brotli.Scalars
