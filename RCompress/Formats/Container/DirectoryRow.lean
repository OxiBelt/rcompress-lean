import RCompress.Formats.Container.JumpChunk
import RCompress.Formats.Container.DirectoryCheck

namespace RCompress.Container.Access
open Wire

structure Row where
  offset : Nat
  header : Header
  start : Nat
  count : Nat
  deriving Repr, DecidableEq, BEq

/-- Recover the payload interval from the exact copied header.
    Preserve nonminimal spellings in all address arithmetic. -/
def recover (e : Entry) : Option Row := do
  let (n,_,raw) ← Varint.field.run e.head
  let h ← Header.parser.all raw
  if raw.length ≤ n then return ⟨e.ptr,h,e.ptr+e.head.length,n-raw.length⟩
  else none

def actual (e : Located) : Option Row :=
  match e.chunk.value with
  | .content h raw payload =>
    some ⟨e.offset,h,e.offset+(e.chunk.lengthField.length+raw.length),payload.length⟩
  | _ => none

variable {x : Located} {word : Bytes} {h : Header} {raw payload : Bytes}

theorem recovered {i : Nat} {len : Bytes}
    (number : Varint.field.accepts (raw.length+payload.length) len)
    (head : Header.parser.accepts h raw) :
    recover ⟨i,len++raw⟩ = some ⟨i,h,i+(len++raw).length,payload.length⟩ := by
  simp [recover,ByteGrammar.emit number,ByteGrammar.all_iff.mpr head]

theorem item (ok : x.chunk.Word word) (kind : x.chunk.value = .content h raw payload) :
    recover ⟨x.offset,x.chunk.lengthField++raw⟩ =
      some ⟨x.offset,h,x.offset+(x.chunk.lengthField.length+raw.length),payload.length⟩ := by
  obtain ⟨eq,head⟩ := Chunk.content_prefix ok kind
  have length := ok.length
  rw [eq,List.length_append,List.length_append,Chunk.size] at length
  have num : Varint.field.accepts (raw.length+payload.length) x.chunk.lengthField := by
    rw [show raw.length+payload.length = x.chunk.payloadSize by omega]
    exact ok.1
  simpa [List.length_append] using recovered (i := x.offset) num head

end RCompress.Container.Access
