import RCompress.Formats.Container.Archive
import RCompress.Formats.Container.Builder
import RCompress.Formats.Container.DirectoryMerge

namespace RCompress.Container.Placement
open Builder

structure Split where
  front : List Piece
  back : List Piece

namespace Split

def pos (s : Split) := ptr s.front
def left (s : Split) := rows s.front
def right (s : Split) := locate s.pos (core s.back)

def template (s : Split) : Template :=
  let a := s.left.findSome? Located.echo
  let b := s.right.findSome? Located.echo
  ⟨s.left.filterMap Located.entry,s.right.filterMap Located.entry,
    (a.or b).getD 0,a.isNone && b.isSome⟩

def insert (s : Split) (d : Directory) :=
  s.front ++ [.directory d] ++ s.back

def pick (s : Split) := Streams.choose s.template

end Split
end RCompress.Container.Placement

namespace RCompress.Container.Placement

def slide (x : Nat) (a : Located) : Located := ⟨a.offset+x,a.chunk⟩

theorem translated (i x : Nat) (cs : List Chunk) :
    locate (i+x) cs = (locate i cs).map (slide x) := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    rw [locate,locate,List.map_cons,Nat.add_right_comm,ih];rfl

theorem rows_shift (x : Nat) (ys : List Located) :
    (ys.map (slide x)).filterMap Located.entry =
      (ys.filterMap Located.entry).map (relocate x) := by
  induction ys with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.filterMap_cons,List.filterMap_cons,ih]
    simp only [slide,Located.entry]
    cases c.chunk.value <;> rfl

theorem echo_shift (x : Nat) (ys : List Located) :
    (ys.map (slide x)).findSome? Located.echo =
      (ys.findSome? Located.echo).map (·+x) := by
  induction ys with
  | nil => rfl
  | cons c cs ih =>
    have e : (slide x c).echo = c.echo.map (·+x) := by
      simp only [slide,Located.echo]
      cases c.chunk.value with
      | content h _ _ => obtain ⟨k,_⟩ := h;cases k <;> rfl
      | _ => rfl
    rw [List.map_cons,List.findSome?,List.findSome?,e]
    cases c.echo <;> first | rfl | exact ih

end RCompress.Container.Placement

namespace RCompress.Container.Placement

theorem monotone (cs : List Chunk) (i : Nat) :
    let addrs := ((locate i cs).filterMap Located.entry).map Entry.ptr
    addrs.Pairwise (· ≤ ·) ∧ ∀ a ∈ addrs, i ≤ a := by
  induction cs generalizing i with
  | nil => simp [locate]
  | cons c cs ih =>
    obtain ⟨order,low⟩ := ih (i+c.size)
    have bound : ∀ a ∈ ((locate (i+c.size) cs).filterMap Located.entry).map Entry.ptr,
        i ≤ a := fun a h => Nat.le_trans (Nat.le_add_right ..) (low a h)
    simp only [locate,List.filterMap_cons]
    cases h : Located.entry ⟨i,c⟩ with
    | none => exact ⟨order,bound⟩
    | some e =>
      have eq : e.ptr = i := by
        unfold Located.entry at h
        split at h
        next => cases h;rfl
        next => contradiction
      simp only [List.map_cons,eq,List.pairwise_cons,List.forall_mem_cons]
      exact ⟨⟨bound,order⟩,Nat.le_refl _,bound⟩

namespace Split

theorem ordered (s : Split) : Streams.Ordered s.template :=
  (monotone (Builder.core s.back) s.pos).1

theorem picked {s : Split} {d : Directory} (hit : s.pick = some d) :
    Chunk.Writable (.directory d) ∧
      d = shifted s.template (Chunk.put (.directory d)).length := by
  rw [pick,Streams.choices s.ordered] at hit
  obtain ⟨ok,rfl⟩ := chosen.mp hit
  have span := exact_span (t := s.template) ok.1
  rw [target] at span
  exact ⟨ok,by rw [span]⟩

end Split
end RCompress.Container.Placement

namespace RCompress.Container.Placement.Split
open Builder

def slot (s : Split) (d : Directory) : Located :=
  ⟨s.pos,Chunk.make (.directory d)⟩

def moved (s : Split) (d : Directory) :=
  s.right.map (slide (Chunk.put (.directory d)).length)

theorem placement (s : Split) (d : Directory) :
    rows (s.insert d) = s.left ++ s.slot d :: s.moved d := by
  simp only [left,rows,insert,offsets_eq,core,List.map_append,List.map_cons,
    List.append_assoc,List.singleton_append]
  rw [locate_append,locate,Chunk.make_size,translated]
  rfl

theorem first_echo (a b : Option Nat) (x : Nat) :
    (a.or (b.map (·+x))).getD 0 =
      if a.isNone && b.isSome then (a.or b).getD 0 + x else (a.or b).getD 0 := by
  cases a <;> cases b <;> rfl

theorem copy (s : Split) (d : Directory) :
    expected (rows (s.insert d)) = shifted s.template (Chunk.put (.directory d)).length := by
  rw [placement,expected,List.findSome?_append,List.findSome?,List.filterMap_append,
    List.filterMap_cons]
  simp only [show (s.slot d).echo = none from rfl,show (s.slot d).entry = none from rfl,
    moved,rows_shift,echo_shift,shifted,template]
  rw [first_echo]
  split <;> simp_all

end RCompress.Container.Placement.Split

namespace RCompress.Container.Placement.Split
open Builder

def Plain (s : Split) : Prop :=
  (∀ v ∈ s.front ++ s.back, Chunk.Writable v) ∧
  (s.left ++ s.right).filterMap Located.directory = [] ∧
  (s.left ++ s.right).filterMap Located.footer = []

theorem shift_dir (xs : List Located) (k : Nat) (h : xs.filterMap Located.directory = []) :
    (xs.map (slide k)).filterMap Located.directory = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have pair : (slide k a).directory = a.directory.map (fun (n,d) => (n+k,d)) := by
      simp only [slide,Located.directory]
      cases a.chunk.value <;> rfl
    rw [List.filterMap_cons] at h
    cases e : a.directory with
    | none =>
      rw [e] at h
      rw [List.map_cons,List.filterMap_cons,pair,e]
      exact ih h
    | some => rw [e] at h;contradiction

theorem shift_foot (xs : List Located) (k : Nat) (h : xs.filterMap Located.footer = []) :
    (xs.map (slide k)).filterMap Located.footer = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have pair : (slide k a).footer = a.footer.map (fun (n,d) => (n+k,d)) := by
      simp only [slide,Located.footer]
      cases a.chunk.value <;> rfl
    rw [List.filterMap_cons] at h
    cases e : a.footer with
    | none =>
      rw [e] at h
      rw [List.map_cons,List.filterMap_cons,pair,e]
      exact ih h
    | some => rw [e] at h;contradiction

theorem sole {s : Split} {d : Directory} (plain : s.Plain) :
    (rows (s.insert d)).filterMap Located.directory = [(s.pos,d)] ∧
    (rows (s.insert d)).filterMap Located.footer = [] := by
  obtain ⟨_,a,b⟩ := plain
  rw [List.filterMap_append,List.append_eq_nil_iff] at a b
  rw [placement,List.filterMap_append,List.filterMap_append,a.1,b.1,
    List.filterMap_cons,List.filterMap_cons,moved,shift_dir _ _ a.2,shift_foot _ _ b.2]
  exact ⟨rfl,rfl⟩

theorem listed {s : Split} {d : Directory} (plain : s.Plain) (hit : s.pick = some d) :
    DirectoryAt (rows (s.insert d)) s.pos := by
  apply DirectoryAt.one
  rw [(sole plain).1,copy]
  exact congrArg (fun z => [(s.pos,z)]) (picked hit).2

end RCompress.Container.Placement.Split

namespace RCompress.Container.Placement.Split
open Builder

/-- The signature, original chunks and inserted directory are complete
    before this minimal footer. Its optional final size is omitted. -/
def footer (s : Split) := Footer.mk 0 s.pos
def complete (s : Split) (d : Directory) := s.insert d ++ [.footer s.footer]

def file (s : Split) (p : Profile) (d : Directory) :=
  Frame.mk (p.convention.encode true) (core (s.complete d))

def bytes (s : Split) (p : Profile) (d : Directory) :=
  Frame.put (p.convention.encode true) (s.complete d)

/-- Both inserted chunks project to ordinary non-data events.
    Inserting between metadata and its resource can be illegal. -/
def orderEvents (s : Split) : List Event :=
  s.left.filterMap event ++ [.other] ++ s.right.filterMap event ++ [.other]

def allowed (s : Split) : Bool :=
  s.pos < 2^63 && (scan false .other 0 s.orderEvents).any (0 < ·)

def emit (s : Split) (p : Profile) : Option Bytes :=
  if s.allowed then s.pick.map (s.bytes p) else none

end RCompress.Container.Placement.Split

namespace RCompress.Container.Placement.Split
open Builder

def lastRow (s : Split) (d : Directory) :=
  Located.mk (ptr (s.insert d)) (Chunk.make (.footer s.footer))

theorem entries (s : Split) (p : Profile) (d : Directory) :
    (s.file p d).entries = rows (s.insert d) ++ [s.lastRow d] := by
  simp only [file,Frame.entries,offsets_eq,complete,core,List.map_append,
    List.map_cons,locate_append,rows,lastRow,ptr]
  rfl

theorem event_shift (xs : List Located) (k : Nat) :
    (xs.map (slide k)).filterMap event = xs.filterMap event := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.filterMap_cons,List.filterMap_cons,ih];rfl

theorem events (s : Split) (p : Profile) (d : Directory) :
    (s.file p d).entries.filterMap event = s.orderEvents := by
  rw [entries,placement,List.filterMap_append,List.filterMap_append,List.filterMap_cons,
    moved,event_shift,orderEvents]
  simp only [List.append_assoc,List.singleton_append]
  rfl

theorem match_entries {s : Split} {d : Directory} (p : Profile) (plain : s.Plain)
    (hit : s.pick = some d) : DirectoryAt (s.file p d).entries s.pos := by
  have e : expected (s.file p d).entries = d := by
    have endrow : [s.lastRow d].filterMap Located.entry = [] := rfl
    have no : [s.lastRow d].findSome? Located.echo = none := rfl
    have prior : expected (rows (s.insert d)) = d := by rw [copy];exact (picked hit).2.symm
    refine Eq.trans ?_ prior
    rw [entries,expected,expected,List.findSome?_append,List.filterMap_append,no,endrow]
    simp
  apply DirectoryAt.one
  rw [e,entries,List.filterMap_append,(sole plain).1]
  rfl

theorem last {s : Split} {d : Directory} (p : Profile) (plain : s.Plain) :
    (s.file p d).entries.filterMap Located.footer = [((s.lastRow d).offset,s.footer)] ∧
    Last p (s.file p d).entries (s.lastRow d).offset := by
  have row : (s.lastRow d).isPad = false := rfl
  constructor
  · rw [entries,List.filterMap_append,(sole plain).2];rfl
  · rw [Last,entries,ending]
    split <;> simp [List.filter_append,List.getLast?_append,row]
    all_goals rfl

end RCompress.Container.Placement.Split

namespace RCompress.Container.Placement.Split

variable {s : Split} {p : Profile} {d : Directory} {xs : Bytes}

theorem allowed_iff : s.allowed ↔
    s.pos < 2^63 ∧ ValidOrder s.orderEvents ∧ 0 < s.orderEvents.countP Event.starts := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,scan_iff,
    Nat.zero_add,ValidOrder]
  grind

theorem written (plain : s.Plain) (ok : s.allowed) (hit : s.pick = some d) (p : Profile) :
    Frame.parse (s.bytes p d) = some (s.file p d) := by
  refine Frame.roundtrip (p.convention.inverse true).2 ?_
  have term : s.footer.Valid := ⟨by change 0 < 2^63;decide,(allowed_iff.mp ok).1⟩
  have fit := (Footer.written term).valid.2.2
  have small : Chunk.Writable (.footer s.footer) := by
    exact ⟨term,by rw [Piece.put,List.length_cons];omega⟩
  have leftRight := List.forall_mem_append.mp plain.1
  simp only [complete,insert,List.forall_mem_append,List.forall_mem_singleton]
  exact ⟨⟨⟨leftRight.1,(picked hit).1⟩,leftRight.2⟩,small⟩

theorem structured (plain : s.Plain) (ok : s.allowed) (hit : s.pick = some d) (p : Profile) :
    Structure p (s.file p d) (s.bytes p d) := by
  obtain ⟨_,valid,pos⟩ := allowed_iff.mp ok
  have key : p.convention.footer (s.file p d).flags = true :=
    (p.convention.inverse true).1
  refine ⟨Frame.parse_iff.mp (written plain ok hit p),?_⟩
  unfold Layout
  rw [events,key]
  exact ⟨valid,.extended pos (match_entries p plain hit) (last p plain).1 (last p plain).2
    ⟨.inl rfl,rfl⟩⟩

theorem roundtrip (plain : s.Plain) (hit : s.emit p = some xs) :
    ∃ d, s.pick = some d ∧ inspect p xs = some (s.file p d) ∧
      ∀ candidate, Spans s.template candidate → (Chunk.put (.directory d)).length ≤ candidate.length := by
  unfold emit at hit
  split at hit
  next ok =>
    obtain ⟨d,got,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨d,got,inspect_iff.mpr (structured plain ok got p),
      (Streams.shortest s.ordered (Option.map_eq_some_iff.mpr ⟨d,got,rfl⟩ :
        Streams.write s.template = some (Chunk.put (.directory d)))).2.2⟩
  next => contradiction

theorem exists_iff (s : Split) (p : Profile) :
    (∃ xs, s.emit p = some xs) ↔ s.allowed ∧ ∃ a, Spans s.template a := by
  rw [emit,pick,Streams.choices s.ordered,← Option.isSome_iff_exists,feasible]
  by_cases ok : s.allowed
  · rw [ite_eq_left ok,Option.isSome_map,Option.isSome_iff_exists]
    simp [chosen,ok,target]
  · simp [ok]

end RCompress.Container.Placement.Split

namespace RCompress.Container.Placement.Frames
open Experiments.Box

def reserved : Split := ⟨[metadata .metadata [named "file"]],[data .whole [1]]⟩

/-- Five signature and flag bytes plus 113 bytes of padding.
    A one-byte pointer to offset 127 and a two-byte pointer to
    offset 128 both lead to consistent complete frames. -/
def boundary : Split := ⟨[.padding 112],[data .whole []]⟩

def plain (n : Nat) : List Bytes := (List.range n).map fun i =>
  List.replicate (i%11) (UInt8.ofNat i)

def pieces (n : Nat) : List Piece := (plain n).map (data .whole ·)

def both (p : Profile) (s : Brotli.Standard) : Bool :=
  let first := boundary.bytes p (shifted boundary.template 9)
  let other := boundary.bytes p (shifted boundary.template 10)
  let policy : Policy := { profile := p }
  boundary.pos == 118 && other.length == first.length+1 && boundary.emit p == some first &&
    unpack policy s 0 first == some [[]] && unpack policy s 0 other == some [[]] &&
    (reserved.emit p).isNone

def row (p : Profile) (spec : Brotli.Standard) (n k : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let ps := pieces n
  let split : Split := ⟨ps.take k,ps.drop k⟩
  let xs ← split.emit p
  let frame ← inspect p xs
  let expected := plain n
  let count := expected.flatten.length
  let out ← unpack {profile := p} spec count xs
  let d ← split.pick
  let peak := Stream.Debt.Budget.peak (fun e => e.head.length) Stream.Debt.start frame.entries
  if out == expected && Stream.parse (xs.map (fun b => [b])) == some frame &&
      frame == split.file p d && frame.size == xs.length then
    some (xs.length,(Chunk.put (.directory d)).length,peak,split.pos)
  else none

end RCompress.Container.Placement.Frames
