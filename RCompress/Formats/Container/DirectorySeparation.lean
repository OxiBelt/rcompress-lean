import RCompress.Formats.Container.DirectoryGaps
import RCompress.Formats.Container.LayoutRefusal
import RCompress.Formats.Container.PlacedFrame

namespace RCompress.Container.Gaps
open Builder Placement

structure Room (k n : Nat) : Prop where
  nonempty : 0 < n
  pointer : 5+(k+3)*n < 2^63
  body : 2+14*n < 2^63

variable {k : Nat} {xs : List (Fin k)}

def split (xs : List (Fin k)) : Split := ⟨pieces xs,[]⟩
def appendix (ys : List (Fin k)) :=
  Chunk.put (.directory (dir (pieces ys))) ++ Chunk.put (.footer (split ys).footer)

theorem write_piece (v : Piece) (h : v ∈ pieces xs) : Chunk.Writable v := by
  obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp h
  have blank : Chunk.Writable (.padding 0) := ⟨trivial,by decide⟩
  rw [cell,List.mem_append,List.mem_cons] at hit
  rcases hit with left|rfl|right
  · rw [List.eq_of_mem_replicate left];exact blank
  · exact Store.writable (by decide)
  · rw [List.eq_of_mem_replicate right];exact blank

theorem plain (xs : List (Fin k)) : (split xs).Plain := by
  obtain ⟨d,f,_⟩ := skeleton 5 xs
  have z : (split xs).right = [] := rfl
  have a : (split xs).left = items 5 xs := rows_eq xs
  rw [Split.Plain,z,List.append_nil,a]
  refine ⟨?_,d,f⟩
  simp only [split,List.append_nil]
  exact write_piece

theorem normal (n : Nat) : ValidOrder (List.replicate n (.part .whole)) := by
  induction n with
  | zero => exact ⟨Parts.empty,by change Adjacent .other .other;decide⟩
  | succ n ih =>
    rw [List.replicate_succ]
    refine ⟨.whole ih.1,?_⟩
    have edge := ih.2
    rw [Borders]
    refine ⟨by decide,?_⟩
    cases n with
    | zero => change Adjacent (.part .whole) .other;decide
    | succ n =>
      rw [List.replicate_succ,Borders] at edge ⊢
      exact ⟨by decide,edge.2⟩

theorem position (xs : List (Fin k)) :
    (split xs).pos = 5+(k+3)*xs.length := end_pos _ _

theorem approved (h : Room k xs.length) : (split xs).allowed := by
  rw [Split.allowed_iff,position,Split.orderEvents,show (split xs).right = [] from rfl,
    show (split xs).left = items 5 xs from rows_eq xs,(skeleton 5 xs).2.2.2]
  simp only [List.filterMap_nil,List.append_nil ]
  have eq : ∀ n : Nat, (List.replicate n (Event.part .whole)).countP Event.starts = n := by
    intro n;induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.countP_cons,ih];rfl
  refine ⟨h.pointer,?_,?_⟩
  · rw [List.append_assoc];exact (normal xs.length).extended
  · rw [List.countP_append,List.countP_append,eq]
    exact Nat.lt_of_lt_of_le h.nonempty (by omega)

end RCompress.Container.Gaps

namespace RCompress.Container.Gaps
open Builder Placement

variable {k base : Nat} {xs : List (Fin k)}

theorem row_limit (h : base+(k+3)*xs.length < 2^63) :
    (∀ e ∈ headers base xs, e.Valid) ∧
    ((headers base xs).map rowBytes).sum ≤ 14*xs.length := by
  induction xs generalizing base with
  | nil => simp [headers]
  | cons i is ih =>
    rw [List.length_cons,Nat.mul_succ] at h
    have small : base+i.val < 2^63 := by omega
    obtain ⟨ok,le⟩ := ih (base := base+(k+3)) (by omega)
    rw [headers,List.forall_mem_cons,List.map_cons,List.sum_cons,List.length_cons]
    refine ⟨⟨⟨small,by change 4 < 2^63;decide⟩,ok⟩,?_⟩
    have p : SelfSize.width (base+i.val) ≤ 9 := (Wire.Varint.accepts_put small).2
    have w : SelfSize.width 4 ≤ 1 := Wire.Varint.size_iff.mpr ⟨by decide,by decide⟩
    change SelfSize.width (base+i.val)+(SelfSize.width 4+4)+_ ≤ _
    omega

theorem writable (h : Room k xs.length) : Chunk.Writable (.directory (dir (pieces xs))) := by
  obtain ⟨valid,le⟩ := row_limit (xs := xs) h.pointer
  rw [directory]
  refine ⟨⟨by change 0 < 2^63;decide,valid⟩,?_⟩
  rw [body_length]
  have one : SelfSize.width 0 = 1 := by
    rw [SelfSize.width,Wire.Varint.put,ite_eq_left (by decide)];rfl
  simp only [payload,one]
  have := h.body
  omega

theorem stationary (xs : List (Fin k)) (n : Nat) :
    shifted (split xs).template n = dir (pieces xs) := by
  have eq : shifted (split xs).template 0 = dir (pieces xs) := by
    rw [Batch.constant_dir,split,List.append_nil]
  refine Eq.trans ?_ eq
  simp [shifted,Split.template,show (split xs).right = [] from rfl]

theorem selected (h : Room k xs.length) : (split xs).pick = some (dir (pieces xs)) := by
  rw [Split.pick,Streams.choices (split xs).ordered,chosen]
  exact ⟨writable h,(stationary xs _).symm⟩

end RCompress.Container.Gaps

namespace RCompress.Container.Gaps
open Builder Placement

variable {k : Nat} {xs ys : List (Fin k)}

theorem combine (p : Profile) (same : xs.length = ys.length) :
    data p.convention xs ++ appendix ys =
      (split xs).bytes p (dir (pieces ys)) := by
  have pos : (split ys).pos = (split xs).pos := by rw [position,position,same]
  have endEq : (split ys).footer = (split xs).footer := by
    rw [Split.footer,Split.footer,pos]
  rw [data,appendix,endEq,Split.bytes,Frame.put,Frame.put,Split.complete,Split.insert]
  simp [split,List.flatMap_append,List.append_assoc]

theorem correct (p : Profile) (h : Room k xs.length) :
    inspect p (data p.convention xs ++ appendix xs) =
      some ((split xs).file p (dir (pieces xs))) := by
  rw [combine p rfl]
  exact inspect_iff.mpr (Split.structured (plain _) (approved h) (selected h) _)

theorem original (p : Profile) (xs : List (Fin k)) (d : Directory) :
    expected ((split xs).file p d).entries = dir (pieces xs) := by
  let last := (split xs).lastRow d
  have next : [last].filterMap Located.entry = [] := rfl
  have no : [last].findSome? Located.echo = none := rfl
  refine Eq.trans ?_ ((Split.copy (split xs) d).trans (stationary xs _))
  rw [Split.entries,expected,expected,List.findSome?_append,List.filterMap_append,next,no]
  simp

theorem typed (p : Profile) (good : Room k xs.length) (same : xs.length = ys.length) :
    Frame.parse (data p.convention xs ++ appendix ys) =
      some ((split xs).file p (dir (pieces ys))) := by
  rw [combine p same]
  refine Frame.roundtrip (p.convention.inverse true).2 ?_
  have footer : (split xs).footer.Valid :=
    ⟨by change 0 < 2^63;decide,by change (split xs).pos < _;rw [position];exact good.pointer⟩
  have bound := (Footer.written footer).valid.2.2
  have endPiece : Chunk.Writable (.footer (split xs).footer) :=
    ⟨footer,by rw [Piece.put,List.length_cons];omega⟩
  have source := List.forall_mem_append.mp (plain xs).1
  simp only [Split.complete,Split.insert,List.forall_mem_append,List.forall_mem_singleton]
  exact ⟨⟨⟨source.1,writable (same ▸ good)⟩,source.2⟩,endPiece⟩

end RCompress.Container.Gaps

namespace RCompress.Container.Gaps
open Builder Placement

variable {k : Nat} {xs ys : List (Fin k)}

theorem sound (p : Profile) (xs : List (Fin k)) (d : Directory)
    (validate : Layout p ((split xs).file p d).flags ((split xs).file p d).entries
      ((split xs).bytes p d).length) : d = dir (pieces xs) := by
  have closing := validate.2
  have flag : p.convention.footer ((split xs).file p d).flags = true :=
    (p.convention.inverse true).1
  rw [flag] at closing
  have one : ((split xs).file p d).entries.filterMap Located.directory = [((split xs).pos,d)] := by
    rw [Split.entries,List.filterMap_append,(Split.sole (plain xs)).1]
    rfl
  cases closing with
  | extended positive listed last endOk footer =>
    cases listed with
    | none h => rw [one] at h;contradiction
    | one eq =>
      rw [one,original,List.cons.injEq,Prod.mk.injEq] at eq
      exact eq.1.2

theorem separates (p : Profile) (good : Room k xs.length) (same : xs.length = ys.length) :
    (inspect p (data p.convention xs ++ appendix ys)).isSome ↔ xs = ys := by
  constructor
  · intro ok
    obtain ⟨f,hit⟩ := Option.isSome_iff_exists.mp ok
    have parsed := Frame.parse_iff.mpr (inspect_iff.mp hit).1
    have actual := typed p good same
    obtain rfl := Option.some.inj (parsed.symm.trans actual)
    have confirmed := (inspect_iff.mp hit).2
    rw [combine p same] at confirmed
    exact distinguishes.mp (sound p xs _ confirmed).symm
  · rintro rfl
    rw [correct p good];rfl

theorem mismatch (p : Profile) (good : Room k xs.length)
    (same : xs.length = ys.length) (diff : xs ≠ ys) :
    inspect p (data p.convention xs ++ appendix ys) = none := by
  cases h : inspect p (data p.convention xs ++ appendix ys) with
  | none => rfl
  | some f => exact (diff ((separates p good same).mp (by rw [h];rfl))).elim

end RCompress.Container.Gaps
