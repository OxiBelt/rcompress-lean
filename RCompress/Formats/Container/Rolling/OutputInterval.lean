import RCompress.Formats.Container.Rolling.DeliveryQueue

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

/-- The half-open interval from a to b, clipped at the available
    output. In particular a preview can leave a beyond the end. -/
def portion (xs : Bytes) (a b : Nat) := (xs.take b).drop a

theorem length (xs : Bytes) (a b : Nat) :
    (portion xs a b).length = min b xs.length-a := by
  rw [portion,List.length_drop,List.length_take]

theorem first (xs : Bytes) {a b c : Nat} (order : b ≤ c) :
    (portion xs a c).take (b-a) = portion xs a b := by
  rw [portion,← List.drop_take,List.take_take,Nat.min_eq_left order]
  rfl

theorem joined (xs : Bytes) {a b c : Nat} (order : b ≤ c) :
    portion xs a b ++ portion xs (max a b) c = portion xs a c := by
  have cut : (portion xs a c).drop (b-a) = portion xs (max a b) c := by
    rw [portion,portion,List.drop_drop,show a+(b-a) = max a b by omega]
  rw [← first xs order,← cut,List.take_append_drop]

theorem cut (xs : Bytes) (a n b : Nat) :
    let high := max b (a+n)
    (portion xs a high).take n = portion xs a (a+n) ∧
    (portion xs a high).drop n = portion xs (a+n) b := by
  intro high
  constructor
  · simpa using first (a := a) xs (Nat.le_max_right b (a+n))
  · rw [portion,portion,List.drop_drop]
    unfold high
    by_cases small : b ≤ a+n
    · rw [Nat.max_eq_right small,List.drop_take,List.drop_take]
      simp [Nat.sub_eq_zero_of_le small]
    · rw [Nat.max_eq_left (by omega)]

end RCompress.Container.Rolling
