import RCompress.Formats.Zstd.LiteralTagValue
import RCompress.Algorithms.AliasPeek

namespace RCompress.Zstd.Literals.Short
open Wire

variable {h : Header} {front : Bytes}

theorem tag_byte (ok : HeaderSpec h front) (tail : Bytes) :
    14 ≤ value (unpack ((front++tail).take 1)) % 16 ↔ front.length = 5 := by
  have eq := (tag ok).1
  have bounds := ok.bound
  rw [unpack_length] at bounds eq
  cases front with
  | nil => simp at bounds
  | cons x xs =>
    rw [unpack_cons,value_append,octet_length,octet_value,List.length_cons] at eq
    simp [unpack_cons]
    omega

theorem leading (ok : HeaderSpec h front) (small : front.length ≠ 5) (tail : Bytes) :
    note ((front++tail).take 4) = some (h,front.length) := by
  have bound := ok.bound.2.2
  rw [unpack_length] at bound
  have cap : front.length ≤ 4 := by omega
  have hit := (header_iff (xs := front++tail.take (4-front.length))).mpr ⟨_,ok,rfl⟩
  rw [note,List.take_append,List.take_of_length_le cap,hit]
  simp

theorem high_window (ok : HeaderSpec h front) (len : front.length = 5) (tail : Bytes) :
    let top := value (unpack (((front++tail).drop 2).take 3))
    top/64 = h.packed ∧
      (top%64 < 4 ∧ top/64 < 16384 ↔ width h < front.length) := by
  obtain ⟨four,coded,bits,cap⟩ := (tag ok).2 (by rw [unpack_length,len])
  have eq : value (unpack (front.drop 2)) = value (unpack front) / 65536 := by
    have exact := value_append (unpack (front.take 2)) (unpack (front.drop 2))
    have size : (unpack (front.take 2)).length = 16 := by rw [unpack_length,List.length_take,len];rfl
    have fit := value_bound (unpack (front.take 2))
    rw [← unpack_append,List.take_append_drop,size] at exact
    rw [size] at fit
    omega
  have stays : ((front++tail).drop 2).take 3 = front.drop 2 := by
    rw [← show front.length-2 = 3 by omega,← List.drop_take,List.take_left]
  dsimp only
  rw [stays,eq,bits,width,ite_eq_right (Nat.not_lt.mpr coded),four,len]
  simp
  repeat' first | omega | split

end RCompress.Zstd.Literals.Short
