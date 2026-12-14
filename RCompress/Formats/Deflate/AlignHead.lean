import RCompress.Cost.AlignBytes

namespace RCompress.Deflate.Splice.Align
open Wire LZ

/-- Only the last block flag changes relative to a standalone
    encoding at this position. -/
def before (p : Nat) : List Piece → Bits
  | [] => []
  | a::xs => a.bits p false ++ before (p+a.span p) xs

def feed (s : Carry) (p : Nat) : List Piece → Carry
  | [] => s
  | a::xs => feed (s.push (a.bits p false)) (p+a.span p) xs

def commit (xs : List Piece) := (feed {} 0 xs).finish.1

theorem byteCount (p : Nat) (xs : List Piece) :
    (before p xs).length = (encode p xs).length := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    rw [before,encode,List.length_append,List.length_append,Piece.size,Piece.size,ih]

theorem opened (p : Nat) (xs ys : List Piece) (ne : ys ≠ []) :
    encode p (xs++ys) = before p xs ++ encode (endAt p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih =>
    have live : (xs++ys).isEmpty = false := by simp [ne]
    rw [List.cons_append,encode,cons,before,live,Piece.size,ih,List.append_assoc]

theorem fed {s : Carry} (ok : s.Valid) (p : Nat) (xs : List Piece) :
    (feed s p xs).Valid ∧ (feed s p xs).bits = s.bits ++ before p xs := by
  induction xs generalizing s p with
  | nil => exact ⟨ok,(List.append_nil _).symm⟩
  | cons a xs ih =>
    obtain ⟨valid,eq⟩ := Carry.pushed ok (a.bits p false)
    obtain ⟨good,hit⟩ := ih valid (p+a.span p)
    rw [feed];exact ⟨good,by rw [hit,eq,before,List.append_assoc]⟩

theorem committed (xs : List Piece) : commit xs = pack (before 0 xs) := by
  obtain ⟨good,hit⟩ := fed Carry.first 0 xs
  rw [commit,Carry.finished good,hit];rfl

theorem length (xs : List Piece) : (commit xs).length = price xs := by
  rw [committed,price,pack_length,pack_length,byteCount]

theorem graft {xs ys : List Piece} {bs : Bytes} {pad : Bits}
    (aligned : endAt 0 xs%8 = 0) (nonempty : ys ≠ [])
    (eq : unpack bs = encode 0 ys ++ pad) :
    unpack (commit xs ++ bs) = encode 0 (xs++ys) ++ pad := by
  have le : (before 0 xs).length%8 = 0 := by
    rw [byteCount];simpa [endAt] using aligned
  have phase0 : endAt 0 xs%8 = 0%8 := aligned
  rw [unpack_append,committed,unpack_pack,align_already le,eq,
    opened _ _ _ nonempty,phase phase0,List.append_assoc]

end RCompress.Deflate.Splice.Align
