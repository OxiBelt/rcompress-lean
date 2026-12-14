import RCompress.Formats.Deflate.SplicePhase

namespace RCompress.Deflate.Splice
open Wire

def price (xs : List Piece) := (pack (encode 0 xs)).length

theorem start (xs : List Piece) : price xs = charge 0 xs := by
  simp [price,charge,ceiling,pack_length]

def saves (left right : Nat) :=
  0 < left%8 ∧ 0 < right%8 ∧ left%8+right%8 ≤ 8

instance (a b : Nat) : Decidable (saves a b) := by unfold saves;infer_instance

theorem packedSum (a b : Nat) :
    ceiling (a+b) + (if saves a b then 1 else 0) = ceiling a + ceiling b := by
  unfold ceiling saves;split <;> omega

theorem joined (xs ys : List Piece) :
    price (xs++ys) + (if saves (encode 0 xs).length (lead ys) then 1 else 0) =
      price xs + price ys := by
  let n := (encode 0 xs).length
  have eq := offset n 0 ys
  have deal := packedSum n (lead ys)
  rw [start,start,start]
  simp only [charge,Nat.zero_add,follows] at eq ⊢
  unfold n at *
  omega

theorem body_length {xs : List Piece} {bs : Bytes} {pad : Bits}
    (wire : unpack bs = encode 0 xs ++ pad) (short : pad.length < 8) :
    bs.length = price xs := by
  have length := congrArg List.length wire
  rw [unpack_length,List.length_append] at length
  rw [price,pack_length];omega

end RCompress.Deflate.Splice
