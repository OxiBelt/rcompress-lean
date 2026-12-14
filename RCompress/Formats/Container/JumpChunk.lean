import RCompress.Formats.Container.Chunk

namespace RCompress.Container.Access
open Wire

def slice (a : Array UInt8) (i n : Nat) := (a.extract i (i+n)).toList

theorem slice_eq (a : Array UInt8) (i n : Nat) :
    slice a i n = (a.toList.drop i).take n := by
  rw [slice,Array.toList_extract,List.extract_eq_take_drop,Nat.add_sub_cancel_left]

/-- A bounded peek supplies the extent. The second request starts
    again at the chunk beginning to invoke the ordinary grammar. -/
def request (a : Array UInt8) (i : Nat) : Option Nat := do
  let (n,k,_) ← Varint.field.run (slice a i 9)
  if i+k+n ≤ a.size then some (k+n) else none

def readAt (a : Array UInt8) (i : Nat) : Option Chunk := do
  let n ← request a i
  Chunk.parser.all (slice a i n)

variable {a : Array UInt8} {i : Nat} {c : Chunk} {pre wire tail : Bytes}

theorem requested (word : Chunk.Word c wire) (file : a.toList = pre++wire++tail)
    (pos : i = pre.length) : request a i = some c.size := by
  have whole := congrArg List.length file
  rw [Array.length_toList,List.length_append,List.length_append,word.length] at whole
  obtain ⟨len,data,_,_,rfl⟩ := word
  have nine := (Varint.bound len).2.2
  rw [request,slice_eq,file,pos,List.append_assoc pre,List.drop_left,
    List.append_assoc c.lengthField,List.take_append,List.take_of_length_le nine,
    ByteGrammar.emit len]
  have room : pre.length+c.lengthField.length+c.payloadSize ≤ a.size := by
    unfold Chunk.size at whole;omega
  simp [room,Chunk.size]

theorem read (word : Chunk.Word c wire) (file : a.toList = pre++wire++tail)
    (pos : i = pre.length) : readAt a i = some c := by
  have hit := requested word file pos
  have exact : slice a i c.size = wire := by
    rw [slice_eq,file,pos,List.append_assoc,List.drop_left,← word.length,List.take_left]
  simp [readAt,hit,exact,ByteGrammar.all_iff,Chunk.parser_iff,word]

theorem read_iff : readAt a i = some c ↔
    ∃ pre wire tail, Chunk.Word c wire ∧ a.toList = pre++wire++tail ∧ i = pre.length := by
  constructor
  · intro got
    obtain ⟨n,req,ok⟩ := Option.bind_eq_some_iff.mp got
    have word := Chunk.parser_iff.mp (ByteGrammar.all_iff.mp ok)
    have fits : i ≤ a.toList.length := by
      obtain ⟨⟨x,k,_⟩,_,bound⟩ := Option.bind_eq_some_iff.mp req
      dsimp only at bound
      split at bound
      · rw [Array.length_toList];omega
      · contradiction
    refine ⟨a.toList.take i,_,(a.toList.drop i).drop n,word,?_,(List.length_take_of_le fits).symm⟩
    rw [slice_eq,List.append_assoc,List.take_append_drop,List.take_append_drop]
  · rintro ⟨_,_,_,ok,file,off⟩;exact read ok file off

end RCompress.Container.Access
