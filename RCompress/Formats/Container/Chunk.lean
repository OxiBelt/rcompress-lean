import RCompress.Formats.Container.Piece

namespace RCompress.Container
open Wire ByteGrammar

structure Chunk where
  lengthField : Bytes
  payloadSize : Nat
  value : Piece
  deriving Repr, BEq, DecidableEq

namespace Chunk

def size (c : Chunk) := c.lengthField.length+c.payloadSize

def Word (c : Chunk) (bs : Bytes) :=
  Varint.field.accepts c.payloadSize c.lengthField ∧
    ∃ xs, Piece.Word c.value xs ∧ xs.length = c.payloadSize ∧ bs = c.lengthField ++ xs

def parser : ByteGrammar Chunk := do
  let len ← Varint.field.capture
  let body ← segment len.1 Piece.Word Piece.parse (fun _ _ => Piece.parse_iff)
  return ⟨len.2,len.1,body⟩

variable {c : Chunk} {xs : Bytes}

theorem parser_iff : parser.accepts c xs ↔ Word c xs := by
  constructor
  · rintro ⟨⟨k,a⟩,raw,data,⟨h,eq⟩,sub,rfl⟩
    dsimp only at h eq
    subst a
    obtain ⟨body,⟨len,word⟩,rfl⟩ := bind_pure.mp sub
    exact ⟨h,_,word,len,rfl⟩
  · rintro ⟨h,b,word,len,rfl⟩
    exact ⟨(c.payloadSize,c.lengthField),_,_,⟨h,rfl⟩,bind_pure.mpr
      ⟨c.value,⟨len,word⟩,rfl⟩,rfl⟩

theorem Word.length (h : Word c xs) : xs.length = c.size := by
  obtain ⟨_,_,_,eq,rfl⟩ := h
  rw [List.length_append,eq,size]

theorem Word.bounds (h : Word c xs) :
    c.payloadSize < 2^63 ∧ 1 ≤ c.size ∧ c.size ≤ 2^63+8 ∧ c.value.Valid := by
  obtain ⟨var,_,piece,_,_⟩ := h
  have facts := Varint.bound var
  unfold size
  exact ⟨facts.1,by omega,by omega,piece.valid⟩

theorem positive : Positive parser := by
  intro v bs hit
  have h := parser_iff.mp hit
  rw [h.length]
  exact h.bounds.2.1

def make (v : Piece) := Chunk.mk (Varint.put v.put.length) v.put.length v

def put (v : Piece) := blobBytes v.put

def Writable (v : Piece) := v.Valid ∧ v.put.length < 2^63

theorem written {v : Piece} (ok : Writable v) : parser.accepts (make v) (put v) :=
  parser_iff.mpr ⟨Varint.accepts_put ok.2,_,Piece.written ok.1,rfl,rfl⟩

theorem content_prefix (h : Word c xs) {head : Header} {a b : Bytes}
    (item : c.value = .content head a b) :
    xs = (c.lengthField ++ a) ++ b ∧ Header.parser.accepts head a := by
  obtain ⟨_,_,piece,_,rfl⟩ := h
  rw [item] at piece
  cases piece with
  | content _ recognized => exact ⟨(List.append_assoc ..).symm,recognized⟩

end Chunk

/-- Offset is absolute, counted from the beginning of the signature. -/
structure Located where
  offset : Nat
  chunk : Chunk
  deriving Repr, BEq, DecidableEq

def locate (start : Nat) : List Chunk → List Located
  | [] => []
  | c::cs => ⟨start,c⟩ :: locate (start+c.size) cs

def endOffset (start : Nat) (cs : List Chunk) := start + (cs.map Chunk.size).sum

theorem actual_size {cs : List Chunk} {xs : Bytes} (seq : Sequence Chunk.parser cs xs) :
    (cs.map Chunk.size).sum = xs.length := by
  induction seq with
  | nil => rfl
  | cons h _ ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_append,(Chunk.parser_iff.mp h).length]

theorem locate_step {cs : List Chunk} {xs : Bytes} {p : Located} (start : Nat)
    (seq : Sequence Chunk.parser cs xs) (mem : p ∈ locate start cs) :
    ∃ a b r, Chunk.Word p.chunk b ∧ xs = a ++ b ++ r ∧ p.offset = start+a.length := by
  induction seq generalizing start with
  | nil => contradiction
  | @cons c a vs s first more ih =>
    have h := Chunk.parser_iff.mp first
    rcases List.mem_cons.mp mem with eq | tail
    · subst p
      exact ⟨[],a,s,h,rfl,rfl⟩
    · obtain ⟨x,y,z,word,rfl,off⟩ := ih (start+c.size) tail
      exact ⟨a++x,y,z,word,by simp [List.append_assoc],
        by rw [off,List.length_append,h.length,Nat.add_assoc]⟩

theorem addresses {cs : List Chunk} {xs : Bytes} (start : Nat)
    (seq : Sequence Chunk.parser cs xs) :
    (locate start cs).Pairwise fun a b => a.offset + a.chunk.size ≤ b.offset := by
  induction seq generalizing start with
  | nil => simp [locate]
  | @cons c a vs s first more ih =>
    rw [locate,List.pairwise_cons]
    refine ⟨?_,ih _⟩
    intro x mem
    obtain ⟨_,_,_,_,_,e⟩ := locate_step (start+c.size) more mem
    rw [e]
    exact Nat.le_add_right ..

end RCompress.Container
