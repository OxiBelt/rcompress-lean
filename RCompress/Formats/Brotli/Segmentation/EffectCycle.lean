import RCompress.Formats.Brotli.Segmentation.OrderedFragments

namespace RCompress.Brotli.Segment

namespace Lane

namespace Pieces

def upper (b : UInt8) := if 97 ≤ b ∧ b ≤ 122 then b ^^^ 32 else b

theorem byteLaws :
    ∀ b : UInt8, upper (upper b) = upper b ∧
      Rewrite.ferment.unit (upper b) = Rewrite.ferment.unit b ∧
      (b ^^^ 32 ^^^ 32 = b) ∧ (b ^^^ 5 ^^^ 5 = b) := by decide +kernel

theorem unitPeriod (p : Bytes) :
    fermented (fermented (fermented p)) = fermented p ∧
      amount .ferment (fermented p) = amount .ferment p := by
  match p with
  | [] => exact ⟨rfl,rfl⟩
  | [x] =>
    change [upper (upper (upper x))] = [upper x] ∧
      Rewrite.ferment.unit (upper x) = Rewrite.ferment.unit x
    rw [(byteLaws x).1,(byteLaws x).1]
    exact ⟨rfl,(byteLaws x).2.1⟩
  | [x,y] =>
    change [x,y ^^^ 32 ^^^ 32 ^^^ 32] = [x,y ^^^ 32] ∧ _
    exact ⟨by rw [(byteLaws y).2.2.1],rfl⟩
  | [x,y,z] =>
    change [x,y,z ^^^ 5 ^^^ 5 ^^^ 5] = [x,y,z ^^^ 5] ∧ _
    exact ⟨by rw [(byteLaws z).2.2.2],rfl⟩
  | _::_::_::_::_ => exact ⟨rfl,rfl⟩

theorem stable (every first : Bool) (p : Bytes) :
    amount .ferment (emit .ferment every first p) = amount .ferment p := by
  rw [emit]
  split
  · exact (unitPeriod p).2
  · rfl

theorem emitPeriod (every first : Bool) (p : Bytes) :
    let f := emit .ferment every first
    f (f (f p)) = f p := by
  dsimp only
  have step (xs : Bytes) :
      emit .ferment every first (emit .ferment every first xs) =
      if (first || every) && decide (xs.length = amount .ferment xs)
      then fermented (emit .ferment every first xs) else emit .ferment every first xs := by
    conv => lhs;rw [emit,emitLength,stable]
    rfl
  rw [step,emitLength,stable,step]
  conv => rhs;rw [emit]
  split
  next yes =>
    rw [emit,ite_eq_left yes]
    exact (unitPeriod p).1
  next no => simp only [emit,no,Bool.false_eq_true,↓reduceIte]

theorem preserved {p r : Bytes} (ok : Piece .ferment p r) (every first : Bool) :
    Piece .ferment (emit .ferment every first p) (walk .ferment every false r) := by
  have low := List.length_pos_iff.mpr ok.size.1
  refine ⟨⟨List.length_pos_iff.mp (by rw [emitLength];exact low),?_⟩,?_⟩
  · change _ ≤ amount .ferment _
    rw [emitLength,stable];exact ok.size.2
  · rw [emitLength,stable]
    intro h
    rw [ok.final h]
    simp [walk,applyUnits]

theorem period (every first : Bool) (xs : Bytes) :
    let f := walk .ferment every first
    f (f (f xs)) = f xs := by
  dsimp only
  by_cases h : xs = []
  · subst xs;simp [walk,applyUnits]
  obtain ⟨p,r,eq,ok,lt⟩ := decompose .ferment h
  have a := preserved ok every first
  have b := preserved a every first
  have step := emitPeriod every first p
  have small := period every false r
  dsimp only at step small
  rw [eq,ok.execute,a.execute,b.execute,step,small]
termination_by xs.length

theorem cubic (every : Bool) (xs : Bytes) :
    applyUnits .ferment every (applyUnits .ferment every (applyUnits .ferment every xs)) =
      applyUnits .ferment every xs := period every true xs

theorem different :
    applyUnits .ferment true (applyUnits .ferment true [97]) ≠ [97] ∧
    applyUnits .ferment true (applyUnits .ferment true [192,0]) ≠
      applyUnits .ferment true [192,0] := by decide +kernel

end Pieces

end Lane

end RCompress.Brotli.Segment
