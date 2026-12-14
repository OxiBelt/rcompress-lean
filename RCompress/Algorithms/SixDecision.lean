import RCompress.Formats.Zstd.LiteralTagSlice
import RCompress.Algorithms.BlockBypass

namespace RCompress.Zstd.Compact.Six
open Literals.Short Seq.Count

def layout (fetch : Nat → Nat → Bytes) : Option (Bool × Nat) :=
  let lead := fetch 0 1
  if 14 ≤ Wire.value (Wire.unpack lead) % 16 then
    let high := Wire.value (Wire.unpack (fetch 2 3))
    some (decide (high%64 < 4 ∧ high/64 < 16384), 5+high/64)
  else
    (note (lead++fetch 1 3)).map fun (h,d) => (decide (width h < d), d+h.packed)

def ask (p : Rule) (fetch : Nat → Nat → Bytes) :=
  match layout fetch with
  | none => false
  | some (shorter,i) => shorter || gain p (fetch i 2) != 0

def get (xs : Bytes) (i n : Nat) := (xs.drop i).take n

theorem splice (xs : Bytes) : get xs 0 1 ++ get xs 1 3 = xs.take 4 := by
  cases xs <;> rfl

theorem head {h : Literals.Header} {front : Bytes} (ok : Literals.HeaderSpec h front)
    (tail : Bytes) :
    layout (get (front++tail)) =
      some (decide (width h < front.length),front.length+h.packed) := by
  rw [layout]
  dsimp only
  have eq : 14 ≤ Wire.value (Wire.unpack (get (front++tail) 0 1)) % 16 ↔ front.length = 5 := by
    simp only [get,List.drop_zero];exact tag_byte ok tail
  split
  next wide =>
    have len := eq.mp wide
    obtain ⟨offset,price⟩ := high_window ok len tail
    rw [offset] at price
    simp only [get,offset,price,len]
  next short =>
    rw [splice,leading ok (fun hit => short (eq.mpr hit))]
    rfl

theorem decision {xs : Bytes} {h : Literals.Header} {a r : Bytes}
    (valid : divide xs = some (h,a,r)) (p : Rule) :
    ask p (get xs) = decide (forecast p ⟨true,2,xs.length,xs⟩ ≠ 0) := by
  obtain ⟨len,front,ok,rfl⟩ := divide_iff.mp valid
  rw [List.append_assoc,ask,head ok]
  have pos : width h ≤ front.length := by rw [← size];exact (least ok).2.1
  simp only [forecast,predict,List.drop_zero,↓reduceIte]
  rw [← List.append_assoc,located ok]
  have sizeEq : front.length+h.packed = (front++a).length := by rw [List.length_append,len]
  simp only [get,sizeEq,List.drop_left]
  apply Bool.eq_iff_iff.mpr
  simp only [List.length_append,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
  split <;> omega

theorem indexed {a : Array UInt8} {b : Block} {i n w : Nat} (p : Rule)
    (ok : Block.Valid w b) (kind : b.kind = 2) (inside : (divide b.payload).isSome = true)
    (slice : (a.toList.drop i).take n = b.payload) :
    ask p (range a i n) = true ↔ patch p b ≠ b := by
  have eq : range a i n = get b.payload := by funext j m;rw [peek,slice];rfl
  obtain ⟨⟨h,x,r⟩,hit⟩ := Option.isSome_iff_exists.mp inside
  have fee : forecast p ⟨true,2,b.payload.length,b.payload⟩ = forecast p b := by
    simp [forecast,kind]
  rw [eq,decision hit,fee,decide_eq_true_eq,Ne,Ne,zero_iff ok]

end RCompress.Zstd.Compact.Six
