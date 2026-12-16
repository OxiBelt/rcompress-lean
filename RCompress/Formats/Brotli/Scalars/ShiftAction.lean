import RCompress.Formats.Brotli.Scalars.WordRelation

namespace RCompress.Brotli.Scalars

theorem chunkSpec {p : Bytes} {ps : List Bytes}
    (lim : p.length ≤ width p) (tail : p.length < width p → ps = []) :
    (p++ps.flatten).take (width p) = p ∧
    (p++ps.flatten).drop (width p) = ps.flatten := by
  by_cases complete : p.length = width p
  · rw [← complete,List.take_left,List.drop_left]
    exact ⟨rfl,rfl⟩
  rw [tail (by omega),List.flatten_nil,List.append_nil]
  exact ⟨List.take_of_length_le lim,List.drop_eq_nil_of_le lim⟩

theorem apply_step (p : Parameter) (every : Bool) {ps : List Bytes} (ok : Partition ps) :
    applyUnits (.shift p.val) every ps.flatten = (act every (displacement p) ps).flatten := by
  induction ok with
  | nil => rw [List.flatten_nil,applyUnits,ite_eq_left rfl];rfl
  | @cons u us live le last _ ih =>
    obtain ⟨first,rest⟩ := chunkSpec le last
    have nonempty : u++us.flatten ≠ [] := by simp [live]
    have k : (Rewrite.shift p.val).unit ((u++us.flatten).headD 0) = width u := by
      cases u with
      | nil => contradiction
      | cons x xs => exact step x _
    rw [List.flatten_cons,applyUnits,ite_eq_right nonempty]
    simp only [k,first,rest,change,act,List.flatten_cons]
    by_cases fullSize : u.length = width u
    · have eq : move (displacement p) u = shifted p.val u := by
        cases u with
        | nil => contradiction
        | cons x xs => exact full p x xs fullSize
      rw [ite_eq_left fullSize,eq]
      cases every with
      | false => rfl
      | true =>
        rw [mapAll] at ih
        simp [ih]
    · have few : u.length < width u := by omega
      have same : move (displacement p) u = u := by
        cases u with
        | nil => contradiction
        | cons x xs => exact short _ x xs few
      rw [ite_eq_right fullSize,same,last few]
      simp

theorem refines (p : Parameter) (every : Bool) (xs : Bytes) :
    applyUnits (.shift p.val) every xs = applyShift every (displacement p) xs := by
  have eq := apply_step p every (splitCorrect xs).1
  rw [(splitCorrect xs).2] at eq
  exact eq

theorem grammar (p : Parameter) (every : Bool) (xs ys : Bytes) :
    applyUnits (.shift p.val) every xs = ys ↔ Rewrites every (displacement p) xs ys := by
  rw [refines,exactWord]

end RCompress.Brotli.Scalars
