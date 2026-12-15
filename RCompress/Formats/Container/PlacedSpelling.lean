import RCompress.Formats.Container.PeakPlanner
import RCompress.Formats.Container.VarintTerminal

namespace RCompress.Container.Placement.Joint
open Builder

/-- Both metadata chunks retain their raw length and body spelling.
    Ordinary source chunks stay in the original writer's representation. -/
structure Spelling where
  dir : Directory
  rawIndex : Bytes
  indexField : Bytes
  footer : Footer
  rawTail : Bytes
  tailField : Bytes
  deriving Repr, BEq

namespace Spelling

def index (a : Spelling) : Chunk := ⟨a.indexField,a.rawIndex.length,.directory a.dir⟩
def tail (a : Spelling) : Chunk := ⟨a.tailField,a.rawTail.length,.footer a.footer⟩
def prefixBytes (a : Spelling) := a.indexField++a.rawIndex
def lastBytes (a : Spelling) := a.tailField++a.rawTail

def record (a : Spelling) (s : Split) (p : Profile) : Frame :=
  ⟨p.convention.encode true,core s.front ++ a.index :: (core s.back ++ [a.tail])⟩

def ready (a : Spelling) (s : Split) (p : Profile) :=
  Frame.put (p.convention.encode true) s.front ++ a.prefixBytes

def bytes (a : Spelling) (s : Split) (p : Profile) :=
  a.ready s p ++ s.back.flatMap Chunk.put ++ a.lastBytes

def Legal (a : Spelling) (s : Split) (p : Profile) :=
  a.index.Word a.prefixBytes ∧ a.tail.Word a.lastBytes ∧
    Structure p (a.record s p) (a.bytes s p)

def moved (a : Spelling) (s : Split) := s.right.map (slide a.index.size)
def first (a : Spelling) (s : Split) : Located := ⟨s.pos,a.index⟩
def last (a : Spelling) (s : Split) : Located :=
  ⟨endOffset (s.pos+a.index.size) (core s.back),a.tail⟩

theorem entries (a : Spelling) (s : Split) (p : Profile) :
    (a.record s p).entries = s.left ++ a.first s :: (a.moved s ++ [a.last s]) := by
  rw [Frame.entries,offsets_eq,record]
  simp only [locate_append,locate]
  rw [Split.left,rows,offsets_eq,moved,Split.right,← translated]
  rfl

theorem order (a : Spelling) (s : Split) (p : Profile) :
    (a.record s p).entries.filterMap event = s.orderEvents := by
  rw [entries,List.filterMap_append,List.filterMap_cons,List.filterMap_append,moved,
    Split.event_shift,Split.orderEvents]
  simp only [List.append_assoc,List.singleton_append]
  rfl

theorem copy (a : Spelling) (s : Split) (p : Profile) :
    expected (a.record s p).entries = Placement.shifted s.template a.index.size := by
  rw [entries,expected,List.findSome?_append,List.findSome?,List.findSome?_append,
    List.filterMap_append,List.filterMap_cons,List.filterMap_append]
  have no : [a.last s].filterMap Located.entry = [] := rfl
  have other : [a.last s].findSome? Located.echo = none := rfl
  simp only [show (a.first s).echo = none from rfl,show (a.first s).entry = none from rfl,
    other,no,List.append_nil,moved,rows_shift,echo_shift,Placement.shifted,Split.template]
  have e (x : Option Nat) : x.or none = x := by cases x <;> rfl
  rw [e,Split.first_echo]
  rfl

theorem sole (a : Spelling) (p : Profile) {s : Split} (ok : s.Plain) :
    (a.record s p).entries.filterMap Located.directory = [(s.pos,a.dir)] ∧
    (a.record s p).entries.filterMap Located.footer = [((a.last s).offset,a.footer)] := by
  obtain ⟨_,x,y⟩ := ok
  rw [List.filterMap_append,List.append_eq_nil_iff] at x y
  rw [entries]
  simp only [List.filterMap_append,List.filterMap_cons,x.1,y.1,moved,Split.shift_dir _ _ x.2,
    Split.shift_foot _ _ y.2]
  exact ⟨rfl,rfl⟩

end Spelling
end RCompress.Container.Placement.Joint

namespace RCompress.Container.Placement.Joint.Spelling
open Builder

variable {p : Profile} {s : Split} {a : Spelling}

theorem linked (plain : s.Plain) (ok : a.Legal s p) :
    a.dir = Placement.shifted s.template a.index.size ∧
    a.footer.directory = s.pos ∧ s.allowed := by
  obtain ⟨one,two⟩ := sole a p plain
  have flags : p.convention.footer (a.record s p).flags = true := (p.convention.inverse true).1
  have layout := ok.2.2.2
  rw [Layout,order,flags] at layout
  obtain ⟨valid,closed⟩ := layout
  cases closed with
  | extended count indexAt final _ footer =>
    rw [two,List.cons.injEq,Prod.mk.injEq] at final
    obtain ⟨⟨rfl,rfl⟩,_⟩ := final
    cases indexAt with
    | none nope => rw [one] at nope;contradiction
    | one found =>
      rw [one,List.cons.injEq,Prod.mk.injEq] at found
      obtain ⟨⟨rfl,same⟩,_⟩ := found
      have cap : a.footer.Valid := ok.2.1.bounds.2.2.2
      exact ⟨same.trans (copy ..),footer.2,Split.allowed_iff.mpr
        ⟨footer.2 ▸ cap.2,valid,count⟩⟩

theorem possible (plain : s.Plain) (ok : a.Legal s p) :
    s.allowed ∧ Spans s.template a.prefixBytes := by
  obtain ⟨same,_,yes⟩ := linked plain ok
  refine ⟨yes,a.index,ok.1,?_⟩
  change Piece.directory a.dir = _
  rw [target,ok.1.length,same]

theorem length (a : Spelling) (s : Split) (p : Profile) :
    (a.bytes s p).length = ptr (s.front++s.back) + a.prefixBytes.length + a.lastBytes.length ∧
    (a.ready s p).length = s.pos+a.prefixBytes.length := by
  have val := Trade.ptr_put (p.convention.encode true) (s.front++s.back)
  rw [Frame.put,List.flatMap_append] at val
  rw [bytes,ready]
  refine ⟨?_,by rw [List.length_append,Trade.ptr_put];rfl⟩
  rw [← val,Frame.put]
  simp only [List.length_append,List.length_cons]
  omega

end RCompress.Container.Placement.Joint.Spelling

namespace RCompress.Container.Placement.Joint.Spelling
open Wire ByteGrammar Builder

variable {p : Profile} {s : Split} {a : Spelling}

theorem prepend {cs : List Chunk} {xs : Bytes}
    (tail : Sequence Chunk.parser cs xs) {ps : List Piece}
    (good : ∀ x ∈ ps, Chunk.Writable x) :
    Sequence Chunk.parser (core ps ++ cs) (ps.flatMap Chunk.put ++ xs) := by
  induction ps with
  | nil => exact tail
  | cons a ps ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp good
    rw [List.flatMap_cons,List.append_assoc]
    exact .cons (Chunk.written first) (ih more)

theorem parsed (p : Profile) (plain : s.Plain) (idx : a.index.Word a.prefixBytes)
    (tail : a.tail.Word a.lastBytes) :
    (a.record s p).WireWord (a.bytes s p) := by
  have foot : Sequence Chunk.parser [a.tail] a.lastBytes := by
    simpa only [List.append_nil] using Sequence.cons (Chunk.parser_iff.mpr tail) .nil
  have both := List.forall_mem_append.mp plain.1
  have seq := prepend (Sequence.cons (Chunk.parser_iff.mpr idx) (prepend foot both.2)) both.1
  refine ⟨(p.convention.inverse true).2,_,seq,?_⟩
  simp only [bytes,ready,record,Frame.put,List.append_assoc,List.cons_append]

theorem correct (plain : s.Plain) :
    a.Legal s p ↔
    a.index.Word a.prefixBytes ∧ a.tail.Word a.lastBytes ∧ s.allowed ∧
    a.dir = Placement.shifted s.template a.index.size ∧
    a.footer.Matches (a.bytes s p).length s.pos := by
  constructor
  · intro ok
    obtain ⟨same,ptr,allowed⟩ := linked plain ok
    refine ⟨ok.1,ok.2.1,allowed,same,?_,ptr⟩
    have closed := ok.2.2.2.2
    rw [show p.convention.footer (a.record s p).flags = true from (p.convention.inverse true).1]
      at closed
    cases closed with
    | extended _ _ final _ atEnd =>
      rw [(sole a p plain).2,List.cons.injEq,Prod.mk.injEq] at final
      obtain ⟨⟨_,rfl⟩,_⟩ := final
      exact atEnd.1
  · rintro ⟨idx,tail,allowed,same,atEnd⟩
    obtain ⟨_,valid,count⟩ := Split.allowed_iff.mp allowed
    have ⟨dir,footer⟩ := sole a p plain
    refine ⟨idx,tail,parsed p plain idx tail,?_⟩
    rw [Layout,order,
      show p.convention.footer (a.record s p).flags = true from (p.convention.inverse true).1]
    refine ⟨valid,.extended count (.one ?_) footer ?_ atEnd⟩
    · rw [dir,copy,← same]
    · rw [Last,entries,← List.cons_append,← List.append_assoc,Container.ending]
      split
      · rw [List.filter_append,List.getLast?_append];rfl
      · rw [List.getLast?_append];rfl

end RCompress.Container.Placement.Joint.Spelling

namespace RCompress.Container.Placement.Joint.Spelling
open Wire Builder

def canonical (s : Split) (d : Directory) : Spelling :=
  let a := (Piece.directory d).put
  let b := (Piece.footer s.footer).put
  ⟨d,a,Varint.put a.length,s.footer,b,Varint.put b.length⟩

theorem file (s : Split) (d : Directory) (p : Profile) :
    (canonical s d).record s p = s.file p d := by
  simp [record,Split.file,core,Split.complete,Split.insert,List.append_assoc]
  exact ⟨rfl,rfl⟩

theorem emitted (s : Split) (d : Directory) (p : Profile) :
    (canonical s d).bytes s p = s.bytes p d := by
  simp only [bytes,ready,Split.bytes,Frame.put,Split.complete,Split.insert,
    List.flatMap_append,List.append_assoc,List.cons_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  rfl

theorem standard {s : Split} {d : Directory} (plain : s.Plain) (can : s.allowed)
    (picked : s.pick = some d) (p : Profile) : (canonical s d).Legal s p := by
  have foot : s.footer.Valid := ⟨by change 0 < 2^63;decide,(Split.allowed_iff.mp can).1⟩
  have fits := (Footer.written foot).valid.2.2
  have write : Chunk.Writable (.footer s.footer) :=
    ⟨foot,by rw [Piece.put,List.length_cons];omega⟩
  refine ⟨Chunk.parser_iff.mp (Chunk.written (Split.picked picked).1),
    Chunk.parser_iff.mp (Chunk.written write),?_⟩
  rw [file,emitted]
  exact Split.structured plain can picked p

end RCompress.Container.Placement.Joint.Spelling

namespace RCompress.Container.Placement.Joint.Spelling.Samples
open Wire.Varint.Stream.Terminal Builder

/-- Fixed widths for generating test cases only. The caller must still
    validate the resulting raw bytes, including all field bounds. -/
def body (w : Nat) (d : Directory) :=
  9 :: (expand w d.repeated ++ d.entries.flatMap
    (fun e => expand w e.ptr ++ expand w e.head.length ++ e.head))

def tail (w : Nat) (f : Footer) :=
  10 :: ((expand w f.size).reverse ++ (expand w f.directory).reverse)

def make (s : Split) (w u : Nat) (report : Bool) : Spelling :=
  let span := w+(body w (Placement.shifted s.template 0)).length
  let d := Placement.shifted s.template span
  let len := ptr (s.front++s.back) + span + u + (1+2*u)
  let f := Footer.mk (if report then len else 0) s.pos
  let b := body w d
  let t := tail u f
  ⟨d,b,expand w b.length,f,t,expand u t.length⟩

def stale (s : Split) (a : Spelling) : Spelling :=
  let d := Placement.shifted s.template 0
  {a with dir := d, rawIndex := body a.indexField.length d}

end RCompress.Container.Placement.Joint.Spelling.Samples
