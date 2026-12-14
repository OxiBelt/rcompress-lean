import RCompress.Core.BitPrefix
import RCompress.Formats.Deflate.AlignJoin

namespace RCompress.Deflate.Collect
open Wire LZ Splice

/-- A shared suffix in storage units and in bit order. -/
structure Cursor where
  bytes : Bytes
  bits : Bits

def begin (bs : Bytes) : Cursor := ⟨bs,unpack bs⟩
def skip (c : Cursor) (n : Nat) : Cursor := ⟨c.bytes.drop n,c.bits.drop (8*n)⟩

theorem skip_iff (a b : Bytes) : skip (begin (a++b)) a.length = begin b := by
  simp only [begin,skip,← unpackDrop,List.drop_left]

/-- Reuse the initial fuel on every call. Never measure the
    length of the remaining bit list to discover a boundary. -/
def read (budget : Nat) (c : Cursor) := do
  let (ps,ts,tail) ← Splice.scan .complete budget 0 c.bits [] []
  let n := Align.position ps
  let count := ceiling n
  return (ps,ts,c.bytes.take count,Cursor.mk (c.bytes.drop count) (tail.drop (padding n)))

variable {ps : List Piece} {ts : List Token} {bs raw : Bytes} {c : Cursor}
    {cap : Nat} {tail : Bits}

theorem enough (room : 8*bs.length ≤ cap) :
    Splice.scan .complete cap 0 (unpack bs) [] [] = some (ps,ts,tail) ↔
      Layout .complete 0 (unpack bs) ps ts tail := by
  constructor
  · intro hit
    obtain ⟨_,_,ok,rfl,rfl⟩ := Splice.split hit
    exact ok
  · intro ok
    have size := congrArg List.length ok.consumed
    rw [unpack_length,List.length_append] at size
    have go := Splice.replay ok.tokens ok.nonempty ok.original
      (show (encode 0 ps).length ≤ cap by omega) tail [] []
    rw [← ok.consumed] at go
    exact go

theorem slices (ok : Layout .complete 0 (unpack bs) ps ts tail) :
    let n := Align.position ps
    let raw := bs.take (ceiling n)
    let rest := bs.drop (ceiling n)
    Layout .complete 0 (unpack raw) ps ts (tail.take (padding n)) ∧
      (tail.take (padding n)).length < 8 ∧ unpack rest = tail.drop (padding n) := by
  have len : Align.position ps = (encode 0 ps).length := by
    rw [Align.position,Align.end_eq,Align.endAt,Nat.zero_add]
  have total : 8*ceiling (Align.position ps) =
      (encode 0 ps).length + padding (Align.position ps) := by
    rw [len];unfold ceiling padding;omega
  refine ⟨⟨ok.nonempty,ok.original,ok.tokens,?_⟩,?_,?_⟩
  · rw [unpackTake,ok.consumed,total,List.take_length_add_append]
  · rw [List.length_take];unfold padding;omega
  · rw [unpackDrop,ok.consumed,total,List.drop_length_add_append]

theorem read_iff (room : 8*bs.length ≤ cap) :
    read cap (begin bs) = some (ps,ts,raw,c) ↔
      c = begin c.bytes ∧ bs = raw++c.bytes ∧ ∃ pad,
      Layout .complete 0 (unpack raw) ps ts pad ∧ pad.length < 8 := by
  constructor
  · intro hit
    obtain ⟨⟨_,_,tail⟩,step,done⟩ := Option.bind_eq_some_iff.mp hit
    cases done
    obtain ⟨shape,short,eq⟩ := slices ((enough room).mp step)
    exact ⟨by simp only [begin,eq],(List.take_append_drop ..).symm,_,shape,short⟩
  · rintro ⟨same,eq,pad,shape,short⟩
    have all : Layout .complete 0 (unpack bs) ps ts (pad++unpack c.bytes) :=
      ⟨shape.nonempty,shape.original,shape.tokens,
        by rw [eq,unpack_append,shape.consumed,List.append_assoc]⟩
    have rawLen := congrArg List.length shape.consumed
    rw [unpack_length,List.length_append] at rawLen
    have size : Align.position ps = (encode 0 ps).length := by
      rw [Align.position,Align.end_eq,Align.endAt,Nat.zero_add]
    have len : ceiling (Align.position ps) = raw.length := by unfold ceiling;omega
    have gap : padding (Align.position ps) = pad.length := by unfold padding;omega
    have got := (enough room).mpr all
    simp only [read,begin,got,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      len,gap,List.drop_left]
    rw [eq,List.take_left,List.drop_left,same];rfl

end RCompress.Deflate.Collect
