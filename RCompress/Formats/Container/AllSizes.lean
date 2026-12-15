import RCompress.Formats.Container.PriceColumns

namespace RCompress.Container.Placement.Batch
open Builder

def gap (ps : List Piece) (i : Nat) : Split :=
  ⟨ps.take (ps.length-i),ps.drop (ps.length-i)⟩

/-- Query zero follows all pieces. Query n precedes them all.
    This pass computes candidate sizes only, before the range checks. -/
def spans (ps : List Piece) :=
  let cs := rows ps
  Grid.schedule cs (payload (expected cs)) (ps.length+1)

def atGap (ps : List Piece) (i : Nat) (x : Nat) :=
  atSize (gap ps i).template x

def get (ps : List Piece) (i : Nat) : Option Directory :=
  if valid (dir ps) then (spans ps)[i]?.bind (atGap ps i) else none

def emitAt (p : Profile) (ps : List Piece) (i : Nat) : Option Bytes :=
  let s := gap ps i
  if s.allowed then (get ps i).map (s.bytes p) else none

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch
open Builder Activation

variable {ps : List Piece} {i : Nat}

theorem joined (ps : List Piece) (i : Nat) : (gap ps i).front ++ (gap ps i).back = ps :=
  List.take_append_drop ..

theorem back (h : i ≤ ps.length) : (gap ps i).back.length = i := by
  rw [gap,List.length_drop];omega

def reference (ps : List Piece) :=
  Clock.reference frame (payload (dir ps)) (marks (catalog (rows ps)))

theorem sequence (ps : List Piece) :
    spans ps = (List.range (ps.length+1)).map (reference ps) :=
  Grid.schedule_eq (Grid.forward ps) _ _

theorem count (ps : List Piece) : (spans ps).length = ps.length+1 := by
  rw [sequence,List.length_map,List.length_range]

theorem lookup (legal : (dir ps).Valid) (within : i ≤ ps.length) :
    (spans ps)[i]? = some (Placement.solve (gap ps i).template) := by
  have h := one_gap (gap ps i) (by rw [joined];exact legal)
  rw [joined,back within] at h
  rw [sequence,List.getElem?_map,List.getElem?_eq_getElem (by rw [List.length_range];omega),
    List.getElem_range,Option.map_some]
  exact congrArg some h

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch
open Builder

variable {ps : List Piece} {i : Nat}

theorem safe_base (s : Split) {d : Directory} (picked : s.pick = some d) :
    valid (dir (s.front++s.back)) := by
  rw [Split.pick,Streams.choices s.ordered] at picked
  obtain ⟨ok,rfl⟩ := chosen.mp picked
  rw [← constant_dir,valid_iff]
  exact writable_below (Nat.zero_le _) s.template ok

theorem get_eq (within : i ≤ ps.length) : get ps i = (gap ps i).pick := by
  rw [get]
  split
  next ok =>
    have legal : (dir ps).Valid := (valid_iff.mp ok).1
    rw [lookup legal within,Option.bind_some,Split.pick,Streams.choices (gap ps i).ordered]
    rfl
  next bad =>
    cases h : (gap ps i).pick with
    | none => rfl
    | some d =>
      have check := safe_base _ h
      rw [joined] at check
      contradiction

theorem emit_eq (p : Profile) (within : i ≤ ps.length) :
    emitAt p ps i = (gap ps i).emit p := by
  simp only [emitAt,get_eq within,Split.emit]

theorem outside (h : ps.length < i) : get ps i = none := by
  rw [get,List.getElem?_eq_none (by rw [count];omega)]
  simp

theorem roundtrip {p : Profile} {xs : Bytes} (within : i ≤ ps.length)
    (plain : (gap ps i).Plain) (hit : emitAt p ps i = some xs) :
    ∃ d, get ps i = some d ∧ inspect p xs = some ((gap ps i).file p d) ∧
      ∀ a, Spans (gap ps i).template a → (Chunk.put (.directory d)).length ≤ a.length := by
  rw [emit_eq p within] at hit
  rw [get_eq within]
  exact Split.roundtrip plain hit

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch
open Builder Activation

theorem sorted (ps : List Piece) : (spans ps).Pairwise (· ≤ ·) := by
  rw [sequence,List.pairwise_map]
  exact List.pairwise_lt_range.imp
    (fun lt => Batch.monotone frame_mono _ _ (Nat.le_of_lt lt))

theorem increasing {ps : List Piece} {i j : Nat} (ij : i ≤ j) (within : j ≤ ps.length)
    (legal : (dir ps).Valid) :
    Placement.solve (gap ps i).template ≤ Placement.solve (gap ps j).template := by
  have one := lookup legal (Nat.le_trans ij within)
  have two := lookup legal within
  rw [sequence,List.getElem?_map,List.getElem?_eq_getElem (by rw [List.length_range];omega),
    List.getElem_range,Option.map_some] at one two
  rw [← Option.some.inj one,← Option.some.inj two]
  exact Batch.monotone frame_mono _ _ ij

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch
open Builder

def comparisons (ps : List Piece) :=
  let cs := rows ps
  Grid.work cs + (Grid.traffic cs (payload (expected cs)) (ps.length+1)).probes

theorem linear (ps : List Piece) :
    comparisons ps ≤ 33*(dir ps).entries.length+ps.length+34 := by
  have h := (Grid.cost (rows ps) (payload (dir ps)) (ps.length+1)).2.1
  have small := compact (rows ps)
  change Grid.work (rows ps)+
      (Grid.traffic (rows ps) (payload (dir ps)) (ps.length+1)).probes ≤
    33*((rows ps).filterMap Located.entry).length + ps.length+34
  omega

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch.Gaps
open Experiments.Box

def groups : List (String × List Piece) :=
  [("empty",[]),("only-padding",[.padding 0]),("two-roots",[.padding 112,data .whole []]),
   ("adjacent",[metadata .metadata [named "unit"],data .whole [1],metadata .post []]),
   ("interleave",[.padding 1,metadata .metadata [],.padding 2,data .whole [],.padding 0]),
   ("partial",[data .first [1],data .middle [2],data .last [3]])] ++
  [1,4,8,16,32,64].flatMap fun n =>
    [("raw-" ++ toString n,Frames.pieces n),
     ("repeat-" ++ toString n,Grid.Trials.input n 3)]

def candidate (p : Profile) (ps : List Piece) (i size : Nat) : Option Bytes :=
  let s := gap ps i
  if s.allowed then (atGap ps i size).map (s.bytes p) else none

end RCompress.Container.Placement.Batch.Gaps
