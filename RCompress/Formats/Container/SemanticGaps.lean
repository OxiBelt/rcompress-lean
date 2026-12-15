import RCompress.Formats.Container.SourceLimit
import RCompress.Experiments.Archive
import RCompress.Experiments.DirectoryInputs

namespace RCompress.Container.Transport
open Placement Builder

def carry (a : Located) (old : Bool) : Bool :=
  match a.chunk.value with
  | .padding _ => old
  | .content h _ _ => inherits h.codec
  | _ => false

theorem scan (xs : List Located) : xs.foldr carry false = barrier xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.foldr_cons,ih,barrier];rfl

def flags (ps : List Piece) := ((rows ps).scanr carry false).reverse

theorem slots (ps : List Piece) : (flags ps).length = ps.length+1 := by
  simp [flags,Trade.rows_length]

theorem current {ps : List Piece} {i : Nat} (ok : i ≤ ps.length) :
    (flags ps)[i]? = some (barrier (Batch.gap ps i).right) := by
  rw [flags,List.getElem?_reverse (by rw [List.length_scanr,Trade.rows_length];omega)]
  rw [List.getElem?_eq_getElem (by rw [List.length_scanr,Trade.rows_length];omega)]
  simp only [List.getElem_scanr,List.length_scanr,Trade.rows_length,Nat.add_sub_cancel,scan,
    Trade.previous.2]

def permit (limit : Nat) (needs : Bool) (a : Trade.Site) :=
  decide (limit ≤ a.pos) && !needs

def accepted (ps : List Piece) (a : Trade.Site) :=
  let g := Batch.gap ps a.query
  decide (threshold ps ≤ g.pos) && !barrier g.right

def mask (ps : List Piece) :=
  let base := threshold ps
  (Joint.candidates ps).zipWith (fun x b => x.filter (permit base b)) (flags ps)

def safe (ps : List Piece) := (mask ps).filterMap id

theorem address {ps : List Piece} {i : Nat} {a : Trade.Site}
    (hit : (Joint.candidates ps)[i]? = some (some a)) :
    a.query = i ∧ a.pos = (Batch.gap ps i).pos := by
  rw [Joint.batch,List.getElem?_map] at hit
  obtain ⟨v,atI,eq⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨b,rfl,rfl⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨x,rfl⟩ := Trade.row atI
  exact ⟨rfl,rfl⟩

theorem vector (ps : List Piece) :
    mask ps = (Joint.candidates ps).map (Option.filter (accepted ps)) := by
  apply List.ext_getElem?
  intro i
  rw [mask,List.getElem?_map,List.getElem?_zipWith]
  cases h : (Joint.candidates ps)[i]? with
  | none => rfl
  | some x =>
    have le := (List.getElem?_eq_some_iff.mp h).choose
    rw [Joint.slots] at le
    rw [current (by omega : i ≤ ps.length)]
    cases x with
    | none => rfl
    | some a =>
      obtain ⟨eq,pos⟩ := address h
      simp only [Option.map_some,Option.filter,permit,accepted,eq,pos]

theorem filtering (ps : List Piece) : safe ps = (Joint.live ps).filter (accepted ps) := by
  rw [safe,vector,List.filterMap_map,Joint.live,List.filter_filterMap];rfl

theorem layout (ps : List Piece) : Trade.Layout (safe ps) := by
  rw [filtering]
  have h := Joint.shape ps
  exact ⟨h.order.sublist List.filter_sublist,fun a mem => h.amount a (List.mem_filter.mp mem).1⟩

end RCompress.Container.Transport

namespace RCompress.Container.Transport
open Placement RCompress.Container.Stream

def allowed (ps : List Piece) (i : Nat) :=
  let g := Batch.gap ps i
  threshold ps ≤ g.pos ∧ barrier g.right = false

theorem perGap (ps : List Piece) (a : Trade.Site) :
    accepted ps a ↔ allowed ps a.query := by simp [accepted,allowed]

variable {p : Policy} {spec : Brotli.Standard} {ps : List Piece} {k i : Nat} {out : Archive × Nat}
    {a : Joint.Spelling} {parts : List Bytes}

theorem transfer (guarded : Bool) (source : payload p spec k ps = some out)
    (ok : a.Legal (Batch.gap ps i) p.profile)
    (wire : parts.flatten = a.bytes (Batch.gap ps i) p.profile) (can : allowed ps i) :
    let g := Batch.gap ps i
    Fixed g a.index.size ∧
    Packed.decode guarded p spec k full parts = some (publish (shift g.pos a.index.size) out) := by
  have fixed := (test ps i ok.1.bounds.2.1).mpr can.1
  refine ⟨fixed,?_⟩
  rw [all guarded spec k ok fixed wire,can.2,Batch.joined,source]
  rfl

theorem iff_exec (guarded : Bool) (source : payload p spec k ps = some out)
    (ok : a.Legal (Batch.gap ps i) p.profile)
    (wire : parts.flatten = a.bytes (Batch.gap ps i) p.profile) :
    allowed ps i ↔ Fixed (Batch.gap ps i) a.index.size ∧
      (Packed.decode guarded p spec k full parts).isSome := by
  constructor
  · intro h
    obtain ⟨fixed,yes⟩ := transfer guarded source ok wire h
    exact ⟨fixed,by rw [yes];rfl⟩
  · rintro ⟨fixed,hit⟩
    refine ⟨(test ps i ok.1.bounds.2.1).mp fixed,?_⟩
    cases h : barrier (Batch.gap ps i).right with
    | false => rfl
    | true =>
      rw [refusal spec k full guarded ok h wire] at hit
      contradiction

end RCompress.Container.Transport
