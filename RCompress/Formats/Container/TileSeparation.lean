import RCompress.Formats.Container.TileCounting
import RCompress.Formats.Container.LayoutRefusal

namespace RCompress.Container.Trailing
open Placement Builder

def after (ps : List Piece) : Split := ⟨ps,[]⟩

def appendix (ps : List Piece) :=
  Chunk.put (.directory (dir ps)) ++ Chunk.put (.footer (after ps).footer)

structure Ready (ps : List Piece) : Prop where
  plain : (after ps).Plain
  ok : (after ps).allowed
  writable : Chunk.Writable (.directory (dir ps))

variable {ps qs : List Piece}

theorem stationary (ps : List Piece) (x : Nat) :
    shifted (after ps).template x = dir ps := by
  have init : shifted (after ps).template 0 = dir ps := by
    rw [Batch.constant_dir,after,List.append_nil]
  refine Eq.trans ?_ init
  simp [shifted,Split.template,show (after ps).right = [] from rfl]

theorem selected (ok : Ready ps) : (after ps).pick = some (dir ps) := by
  rw [Split.pick,Streams.choices (after ps).ordered,chosen]
  exact ⟨ok.writable,(stationary ps _).symm⟩

theorem combine (p : Profile) (same : ptr ps = ptr qs) :
    Frame.put (p.convention.encode true) ps ++ appendix qs =
      (after ps).bytes p (dir qs) := by
  have pos : (after qs).footer = (after ps).footer := by
    change Footer.mk 0 (ptr qs) = Footer.mk 0 (ptr ps)
    rw [same]
  rw [Frame.put,appendix,pos,Split.bytes,Frame.put,Split.complete,Split.insert]
  simp [after,List.flatMap_append,List.append_assoc]

theorem typed (p : Profile) (ok : Ready ps) (fits : Ready qs) :
    Frame.parse ((after ps).bytes p (dir qs)) = some ((after ps).file p (dir qs)) := by
  refine Frame.roundtrip (p.convention.inverse true).2 ?_
  have footer : (after ps).footer.Valid :=
    ⟨by change 0 < 2^63;decide,(Split.allowed_iff.mp ok.ok).1⟩
  have bound := (Footer.written footer).valid.2.2
  have valid : Chunk.Writable (.footer (after ps).footer) :=
    ⟨footer,by rw [Piece.put,List.length_cons];omega⟩
  have raw := List.forall_mem_append.mp ok.plain.1
  simp only [Split.complete,Split.insert,List.forall_mem_append,List.forall_mem_singleton]
  exact ⟨⟨⟨raw.1,fits.writable⟩,raw.2⟩,valid⟩

end RCompress.Container.Trailing

namespace RCompress.Container.Trailing
open Placement Builder

variable {ps qs : List Piece}

theorem accepted (p : Profile) (ok : Ready ps) :
    inspect p (Frame.put (p.convention.encode true) ps ++ appendix ps) =
      some ((after ps).file p (dir ps)) := by
  rw [combine p rfl]
  exact inspect_iff.mpr (Split.structured ok.plain ok.ok (selected ok) p)

theorem response (p : Profile) (ps : List Piece) (d : Directory) :
    expected ((after ps).file p d).entries = dir ps := by
  have no : [(after ps).lastRow d].filterMap Located.entry = [] := rfl
  have tail : [(after ps).lastRow d].findSome? Located.echo = none := rfl
  refine Eq.trans ?_ ((Split.copy (after ps) d).trans (stationary ps _))
  rw [Split.entries,expected,expected,List.findSome?_append,List.filterMap_append,tail,no]
  simp

theorem compare (p : Profile) (left : Ready ps) (right : Ready qs) (size : ptr ps = ptr qs) :
    (inspect p (Frame.put (p.convention.encode true) ps ++ appendix qs)).isSome ↔
      dir ps = dir qs := by
  rw [combine p size]
  constructor
  · intro yes
    obtain ⟨f,wire⟩ := Option.isSome_iff_exists.mp yes
    have seen := Frame.parse_iff.mpr (inspect_iff.mp wire).1
    obtain rfl := Option.some.inj (seen.symm.trans (typed p left right))
    have closure := (inspect_iff.mp wire).2.2
    have mode : p.convention.footer ((after ps).file p (dir qs)).flags = true :=
      (p.convention.inverse true).1
    rw [mode] at closure
    have single : ((after ps).file p (dir qs)).entries.filterMap Located.directory =
        [((after ps).pos,dir qs)] := by
      rw [Split.entries,List.filterMap_append,(Split.sole left.plain).1]
      rfl
    cases closure with
    | extended _ listing _ _ _ =>
      cases listing with
      | none empty => rw [single] at empty;contradiction
      | one eq =>
        rw [single,response,List.cons.injEq,Prod.mk.injEq] at eq
        exact eq.1.2.symm
  · intro eq
    rw [← eq]
    rw [inspect_iff.mpr (Split.structured left.plain left.ok (selected left) p)]
    rfl

end RCompress.Container.Trailing

namespace RCompress.Container.Tiles
open Placement Builder

def positions : Word → Nat
  | [] => 0
  | none::xs => positions xs
  | some _::xs => positions xs+1

theorem erase (xs : Word) (i : Nat) :
    let cs := locate i (core (xs.map piece))
    cs.filterMap Located.directory = [] ∧ cs.filterMap Located.footer = [] ∧
      cs.filterMap Located.echo = [] ∧
      cs.filterMap event = List.replicate (positions xs) (.part .whole) := by
  induction xs generalizing i with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons t xs ih =>
    obtain ⟨a,b,c,d⟩ := ih (i+(Chunk.make (piece t)).size)
    simp only [core,List.map_cons,locate,List.filterMap_cons]
    unfold core at a b c d
    rw [a,b,c,d]
    cases t with
    | none => exact ⟨rfl,rfl,rfl,rfl⟩
    | some h =>
      rw [positions,List.replicate_succ]
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem shape (xs : Word) :
    let cs := rows (source xs)
    cs.filterMap Located.directory = [] ∧ cs.filterMap Located.footer = [] ∧
      cs.filterMap Located.echo = [] ∧
      cs.filterMap event = List.replicate (positions xs+1) (.part .whole) := by
  have h := erase (some false::xs) 5
  rw [rows,offsets_eq]
  exact h

theorem directory (xs : Word) : dir (source xs) =
    ⟨0,⟨5,copy false⟩ :: entries 9 xs⟩ := by
  rw [dir,expected,record,← List.head?_filterMap,(shape xs).2.2.1];rfl

theorem defined (xs : Word) : (Trailing.after (source xs)).Plain := by
  let z := Trailing.after (source xs)
  have left : z.left = rows (source xs) := rfl
  have right : z.right = [] := rfl
  change z.Plain
  rw [Split.Plain,right,List.append_nil,left]
  refine ⟨?_,(shape xs).1,(shape xs).2.1⟩
  change ∀ v ∈ source xs ++ [], Chunk.Writable v
  rw [List.append_nil,source,List.forall_mem_cons]
  refine ⟨Store.writable (by decide),?_⟩
  intro v mem
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  exact writable t

end RCompress.Container.Tiles

namespace RCompress.Container.Tiles
open Placement Builder

structure Room (n : Nat) : Prop where
  cap : 9+n < 2^63
  charge : 2+14*(1+n/4) < 2^63

theorem header_bound {xs : Word} {b : Nat} (h : b+span xs < 2^63) :
    (∀ e ∈ entries b xs, e.Valid) ∧
    ((entries b xs).map rowBytes).sum ≤ 14*(entries b xs).length := by
  induction xs generalizing b with
  | nil => simp [entries]
  | cons t xs ih =>
    cases t with
    | none =>
      rw [span] at h
      exact ih (b := b+1) (by omega)
    | some hidden =>
      rw [span] at h
      obtain ⟨valid,low⟩ := ih (b := b+4) (by omega)
      have small : b < 2^63 := by omega
      have ptr : SelfSize.width b ≤ 9 := (Wire.Varint.accepts_put small).2
      have body : SelfSize.width 4 ≤ 1 := Wire.Varint.size_iff.mpr ⟨by decide,by decide⟩
      rw [entries,List.forall_mem_cons,List.map_cons,List.sum_cons,List.length_cons]
      refine ⟨⟨⟨small,by change 4 < 2^63;decide⟩,valid⟩,?_⟩
      change SelfSize.width b+(SelfSize.width 4+4)+_ ≤ _
      omega

theorem directory_bound {xs : Word} (ok : Room (span xs)) :
    Chunk.Writable (.directory (dir (source xs))) := by
  have fit : 5 + span (some false::xs) < 2^63 := by rw [span];have := ok.cap;omega
  obtain ⟨good,limit⟩ := header_bound fit
  have all : dir (source xs) = ⟨0,entries 5 (some false::xs)⟩ := directory xs
  rw [all]
  refine ⟨⟨by change 0 < 2^63;decide,good⟩,?_⟩
  have one : SelfSize.width 0 = 1 := by
    rw [SelfSize.width,Wire.Varint.put,ite_eq_left (by decide)];rfl
  rw [body_length]
  simp only [payload,one]
  have a := mass (some false::xs) 5
  rw [span] at a
  have := ok.charge
  omega

end RCompress.Container.Tiles

namespace RCompress.Container.Tiles
open Builder Placement

variable {xs ys : Word}

theorem ready (ok : Room (span xs)) : Trailing.Ready (source xs) := by
  refine ⟨defined xs,?_,directory_bound ok⟩
  rw [Split.allowed_iff]
  let s := Trailing.after (source xs)
  have eq : s.orderEvents =
      List.replicate (positions xs+1) (.part .whole) ++ [Event.other,Event.other] := by
    have left : s.left = rows (source xs) := rfl
    have right : s.right = [] := rfl
    rw [Split.orderEvents,left,right,(shape xs).2.2.2]
    simp
  change s.pos < _ ∧ ValidOrder s.orderEvents ∧ _
  rw [eq]
  refine ⟨by change ptr (source xs) < _;rw [cursor];exact ok.cap,
    (Gaps.normal _).extended,?_⟩
  rw [List.countP_append,List.replicate_succ,List.countP_cons,ite_eq_left (show (Event.part Part.whole).starts = true from rfl)]
  omega

theorem unique (size : span xs = span ys) :
    dir (source xs) = dir (source ys) ↔ xs = ys := by
  rw [directory,directory]
  constructor
  · intro eq
    have equal := congrArg Directory.entries eq
    exact injective 9 size (List.cons.inj equal).2
  · rintro rfl;rfl

theorem recognizes (p : Profile) (ok : Room (span xs)) (size : span xs = span ys) :
    (inspect p (initial p.convention xs ++ Trailing.appendix (source ys))).isSome ↔
    xs = ys := by
  rw [initial,Trailing.compare p (ready ok) (ready (size ▸ ok))
    (by simp only [cursor,size]),unique size]

end RCompress.Container.Tiles
