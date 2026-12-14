import RCompress.Formats.Deflate.FillerMore
import RCompress.Formats.Deflate.SpliceParts

namespace RCompress.Deflate.Splice.Filler
open Wire LZ

theorem floor {payload : Bits} {ts : List Token}
    (valid : Spells .complete (.dynamic payload) ts) : 90 ≤ 3+payload.length := by
  cases valid with
  | dynamic head code =>
    have := Dynamic.full_floor head code
    rw [List.length_append];omega

theorem minimum {s : Bits} {xs : List Piece} {ts : List Token} {p : Nat} (v : Hint)
    (valid : Parts .complete (.dynamic s::xs) ts)
    (endAt : (p+(encode p (.dynamic s::xs)).length)%8 = 0) :
    ((block v (choose p)).bits p false).length ≤ (encode p (.dynamic s::xs)).length := by
  apply shortest v _ endAt
  cases valid with
  | cons head _ =>
    have := floor head
    rw [encode,List.length_append]
    simp only [Piece.bits,List.length_cons];omega

theorem alignedEnd {s : Writer} (ok : s.Valid) (v : Hint) :
    (append s v (choose s.phase)).phase = 0 := by
  rw [← Writer.invariant,(inserted ok ..).2,List.length_append]
  have same := Writer.invariant s
  rw [price,choose];simp only [padding]
  omega

theorem legal {w : Nat} {x y h : Bytes} {a b : List Piece} (v : Hint) (e : Delta)
    (leftPart : Emits .complete w h x a) (rightPart : Emits .complete w [] y b) :
    Stream .complete w h (x++y) (pack (encode 0 (a++[block v e]++b))) := by
  have empty : Emits .complete w [] [] [block v e] :=
    ⟨[],.cons (silent v e) .nil,.nil _⟩
  have joined := leftPart.combine empty
  rw [List.append_nil] at joined
  exact (joined.combine rightPart).stream (by simp)

end RCompress.Deflate.Splice.Filler
