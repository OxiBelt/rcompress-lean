import RCompress.Formats.Deflate.LastAvailable

namespace RCompress.Deflate.Last
open LZ Wire RCompress.Deflate.Dynamic

def charge (b : Books) (xs : Bytes) := PrefixCode.bill b.literals (xs.map UInt8.toNat)

theorem bill (b : Books) (ts : List Token) (out : Bytes) :
    (body b.ll b.dd (patch ts out)).length =
      (Variant.Learn.wire b true ts).length + charge b (added ts out) := by
  rw [Variant.Learn.measure]
  induction ts generalizing out with
  | nil => rfl
  | cons t ts ih =>
    rw [show Variant.Learn.sample true (t::ts) = Variant.Learn.mapToken true t::
      Variant.Learn.sample true ts from rfl]
    cases t with
    | lit c =>
      rw [patch,added,body,body,List.length_append,List.length_append,ih,Nat.add_assoc]
      rfl
    | copy d n =>
      by_cases last : n = 258
      · subst n
        have size : (emit b.ll b.dd (some (.lit (ending out)))).length =
            PrefixCode.width b.literals (ending out).toNat := PrefixCode.book_size ..
        simp only [patch,added,↓reduceIte,body,List.length_append,ih,size,Variant.Learn.mapToken,
          true_and,charge,PrefixCode.bill,List.map_cons,List.sum_cons]
        omega
      · simp only [patch,added,body,List.length_append,ih,
          Variant.Learn.mapToken,last,and_false,↓reduceIte]
        omega

theorem limit (b : Books) (xs : Bytes) : charge b xs ≤ 15*xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have cap := Variant.widths (b := b) x.toNat
    simp only [charge,PrefixCode.bill,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem bounded (b : Books) (ts : List Token) (out : Bytes) :
    (body b.ll b.dd (patch ts out)).length ≤
      (Variant.Learn.wire b true ts).length + 15 * Variant.count258 ts := by
  rw [bill,← (count ts out).1]
  exact Nat.add_le_add_left (limit ..) _

end RCompress.Deflate.Last
