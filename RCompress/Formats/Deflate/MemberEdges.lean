import RCompress.Formats.Deflate.MemberSpan

namespace RCompress.Deflate.Collect
open Wire

def header (c : Cursor) : Option Cursor := do
  let (h,body) ← Gzip.readHeader c.bytes
  return ⟨body,c.bits.drop (8*h.bytes.length)⟩

def trailer (f : Entry) (c : Cursor) : Option Cursor :=
  if c.bytes.take 8 = Inspect.trailer f.info then some (skip c 8) else none

def member (budget k : Nat) (c : Cursor) : Option (Entry × Cursor) := do
  let body ← header c
  let (part,rest) ← payload budget k body
  let tail ← trailer part rest
  return (part,tail)

variable {f : Entry} {bs rest : Bytes} {c : Cursor} {budget k : Nat}

theorem header_iff :
    header (begin bs) = some c ↔
      c = begin c.bytes ∧ ∃ h : Gzip.Header, h.Valid ∧ bs = h.bytes ++ c.bytes := by
  constructor
  · intro hit
    obtain ⟨⟨h,r⟩,found,done⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨valid,rfl⟩ := Gzip.read_iff.mp found
    cases done
    exact ⟨by simp [begin,← unpackDrop],h,valid,rfl⟩
  · rintro ⟨sync,h,valid,rfl⟩
    have got := (Gzip.read_iff (xs := h.bytes++c.bytes) (rest := c.bytes)).mpr ⟨valid,rfl⟩
    simp only [header,begin,got,Option.bind_eq_bind,Option.bind_some,Option.pure_def,← unpackDrop,
      List.drop_left]
    exact congrArg some sync.symm

theorem trailer_iff :
    trailer f (begin bs) = some c ↔
      c = begin c.bytes ∧ bs = Inspect.trailer f.info ++ c.bytes := by
  have len : (Inspect.trailer f.info).length = 8 := by simp [Inspect.trailer]
  constructor
  · intro hit
    rw [trailer] at hit
    split at hit
    next eq =>
      cases hit
      exact ⟨by simp only [begin,skip,unpackDrop],by rw [← eq];exact (List.take_append_drop ..).symm⟩
    next => contradiction
  · rintro ⟨sync,rfl⟩
    have cut := skip_iff (Inspect.trailer f.info) c.bytes
    rw [len] at cut
    rw [trailer,ite_eq_left (by change (Inspect.trailer f.info ++ c.bytes).take 8 = _
                                rw [← len,List.take_left]),cut,sync];rfl

theorem member_iff (bound : 8*bs.length ≤ budget) :
    member budget k (begin bs) = some (f,c) ↔ c = begin c.bytes ∧
      (∃ h : Gzip.Header, h.Valid ∧ bs = h.bytes ++ f.raw ++ Inspect.trailer f.info ++ c.bytes) ∧
      ∃ x, f.Meaning x ∧ x.length ≤ k := by
  constructor
  · intro hit
    obtain ⟨a,start,next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨sync,h,ok,rfl⟩ := header_iff.mp start
    rw [sync] at next
    obtain ⟨⟨e,b⟩,main,more⟩ := Option.bind_eq_some_iff.mp next
    have fit : 8*a.bytes.length ≤ budget := by rw [List.length_append] at bound;omega
    obtain ⟨valid,eq,good⟩ := (payload_iff fit).mp main
    rw [valid] at more
    obtain ⟨_,tail,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨co,endEq⟩ := trailer_iff.mp tail
    exact ⟨co,⟨h,ok,by rw [eq,endEq];simp⟩,good⟩
  · rintro ⟨sync,⟨h,valid,rfl⟩,good⟩
    let suffix := Inspect.trailer f.info ++ c.bytes
    have openAt := (header_iff (c := begin (f.raw++suffix))
      (bs := h.bytes++f.raw++Inspect.trailer f.info++c.bytes)).mpr ⟨rfl,h,valid,by simp [begin,suffix]⟩
    have limit : 8*(f.raw++suffix).length ≤ budget := by
      unfold suffix
      simp only [List.length_append] at bound ⊢;omega
    have body := (payload_iff (f := f) (c := begin suffix) limit).mpr ⟨rfl,rfl,good⟩
    have tr := (trailer_iff (f := f) (bs := suffix)).mpr ⟨sync,rfl⟩
    simp only [member,openAt,body,tr,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

end RCompress.Deflate.Collect
