import RCompress.Formats.Container.Layout
import RCompress.Algorithms.FooterSize

namespace RCompress.Container

theorem locate_append (start : Nat) (a b : List Chunk) :
    locate start (a ++ b) = locate start a ++ locate (endOffset start a) b := by
  induction a generalizing start with
  | nil => simp [locate,endOffset]
  | cons x xs ih => simp [locate,ih,endOffset,Nat.add_assoc]

theorem Borders.extended {p : Event} {xs : List Event} (ok : Borders p xs) :
    Borders p (xs ++ [.other,.other]) := by
  induction xs generalizing p with
  | nil =>
    exact ⟨ok,by simp [Borders,Adjacent]⟩
  | cons e xs ih => exact ⟨ok.1,ih ok.2⟩

theorem ValidOrder.extended {xs : List Event} (ok : ValidOrder xs) :
    ValidOrder (xs ++ [.other,.other]) := by
  refine ⟨?_,ok.2.extended⟩
  simpa [List.filterMap_append,List.filterMap_cons,Event.data] using ok.1

theorem Chunk.make_size (v : Piece) : (Chunk.make v).size = (Chunk.put v).length := by
  simp [Chunk.make,Chunk.size,Chunk.put,blobBytes]

namespace Builder

def core (ps : List Piece) := ps.map Chunk.make
def rows (ps : List Piece) := offsets 5 (core ps)
def dir (ps : List Piece) := expected (rows ps)
def ptr (ps : List Piece) := endOffset 5 (core ps)
def before (ps : List Piece) := ptr ps + (Chunk.put (.directory (dir ps))).length
def foot (ps : List Piece) := SelfSize.footer (before ps) (ptr ps)

def complete (ps : List Piece) := ps ++ [.directory (dir ps),.footer (foot ps)]

def frame (p : Profile) (ps : List Piece) : Frame :=
  ⟨p.convention.encode true,core (complete ps)⟩

def emit (p : Profile) (ps : List Piece) := Frame.put (p.convention.encode true) (complete ps)

structure Ready (ps : List Piece) : Prop where
  writable : ∀ v ∈ ps, Chunk.Writable v
  order : ValidOrder ((rows ps).filterMap event)
  nonempty : 0 < ((rows ps).filterMap event).countP Event.starts
  noDir : (rows ps).filterMap Located.directory = []
  noFooter : (rows ps).filterMap Located.footer = []
  dirFits : Chunk.Writable (.directory (dir ps))
  pointer : ptr ps < 2^63
  total : (foot ps).size < 2^63

variable {ps : List Piece} {p : Profile}

theorem footer_valid (h : Ready ps) : Chunk.Writable (.footer (foot ps)) :=
  SelfSize.writable h.total h.pointer

theorem written (h : Ready ps) (p : Profile) :
    Frame.parse (emit p ps) = some (frame p ps) := by
  apply Frame.roundtrip (p.convention.inverse true).2
  intro v mem
  rcases List.mem_append.mp mem with old | extra
  · exact h.writable v old
  rcases List.mem_cons.mp extra with rfl | tail
  · exact h.dirFits
  · rw [List.mem_singleton.mp tail]; exact footer_valid h

theorem total_size (h : Ready ps) (p : Profile) : (emit p ps).length = (foot ps).size := by
  have count := (Frame.parse_iff.mp (written h p)).size_eq
  rw [← count]
  have solved := SelfSize.exact_total (before := before ps) (ptr := ptr ps) h.total h.pointer
  change before ps + (Chunk.put (.footer (foot ps))).length = (foot ps).size at solved
  simp only [frame,Frame.size,endOffset,complete,core,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Chunk.make_size]
  simpa only [before,ptr,endOffset,core,Nat.add_assoc] using solved

def dirEntry (ps : List Piece) : Located := ⟨ptr ps,Chunk.make (.directory (dir ps))⟩
def footEntry (ps : List Piece) : Located := ⟨before ps,Chunk.make (.footer (foot ps))⟩

theorem layout (p : Profile) (ps : List Piece) :
    (frame p ps).entries = rows ps ++ [dirEntry ps,footEntry ps] := by
  simp only [frame,Frame.entries,complete,core,List.map_append,List.map_cons,List.map_nil,
    offsets_eq,locate_append,locate,Chunk.make_size,dirEntry,footEntry,before,ptr,rows]

theorem directory (h : Ready ps) (p : Profile) :
    DirectoryAt (frame p ps).entries (ptr ps) := by
  apply DirectoryAt.one
  rw [layout,List.filterMap_append,h.noDir]
  have base : expected (rows ps ++ [dirEntry ps,footEntry ps]) = dir ps := by
    have no : [dirEntry ps,footEntry ps].findSome? Located.echo = none := rfl
    have skip : [dirEntry ps,footEntry ps].filterMap Located.entry = [] := rfl
    simp [expected,dir,List.filterMap_append,List.findSome?_append,no,skip]
  rw [base]
  rfl

theorem last (ps : List Piece) (p : Profile) : Last p (frame p ps).entries (before ps) := by
  rw [Last,ending,layout]
  have d : (dirEntry ps).isPad = false := rfl
  have f : (footEntry ps).isPad = false := rfl
  split <;> simp [List.filter_append,List.getLast?_append,d,f]
  all_goals rfl

theorem structured (h : Ready ps) (p : Profile) : Structure p (frame p ps) (emit p ps) := by
  refine ⟨Frame.parse_iff.mp (written h p),?_⟩
  have visible : (frame p ps).entries.filterMap event =
      (rows ps).filterMap event ++ [.other,.other] := by
    rw [layout,List.filterMap_append]
    rfl
  have flags : p.convention.footer (frame p ps).flags = true :=
    (p.convention.inverse true).1
  simp only [Layout,visible,flags,List.countP_append]
  refine ⟨h.order.extended,Closing.extended (f := foot ps) (Nat.lt_of_lt_of_le h.nonempty
    (Nat.le_add_right ..)) (directory h p) ?_ (last ps p) ?_⟩
  · rw [layout,List.filterMap_append,h.noFooter]
    rfl
  · exact ⟨.inr (total_size h p).symm,rfl⟩

theorem roundtrip (h : Ready ps) (p : Profile) : inspect p (emit p ps) = some (frame p ps) :=
  inspect_iff.mpr (structured h p)

end Builder
end RCompress.Container
