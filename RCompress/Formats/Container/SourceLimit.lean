import RCompress.Formats.Container.GapSemantics
import RCompress.Experiments.Container

namespace RCompress.Container.Transport
open Placement

def minimum : Source → Nat
  | .chunk i | .resource i => i+1
  | .hash _ => 0

def need : List Ref → Nat
  | [] => 0
  | r::rs => max (minimum r.source) (need rs)

def amount : Piece → Nat
  | .content ⟨_,.shared _ refs⟩ _ _ => need refs
  | _ => 0

def threshold : List Piece → Nat
  | [] => 0
  | v::vs => max (amount v) (threshold vs)

variable {cut w : Nat}

theorem one (pos : 0 < w) (r : Ref) :
    ref (shift cut w) r = r ↔ minimum r.source ≤ cut := by
  rcases r with ⟨b,(i|i|name)⟩ <;>
    simp [ref,source,minimum,shift] <;> omega

theorem list (pos : 0 < w) (rs : List Ref) :
    rs.map (ref (shift cut w)) = rs ↔ need rs ≤ cut := by
  induction rs with
  | nil => simp [need]
  | cons r rs ih =>
    rw [List.map_cons,List.cons.injEq,one pos,ih,need,Nat.max_le]

theorem fixed (pos : 0 < w) (v : Piece) :
    piece (shift cut w) v = v ↔ amount v ≤ cut := by
  cases v with
  | content h raw xs =>
    rcases h with ⟨_,(_|_|_|⟨_,rs⟩)⟩ <;>
      simp [piece,header,codec,amount,list pos]
  | _ => simp [piece,amount]

theorem complete (pos : 0 < w) (ps : List Piece) :
    (∀ v ∈ ps, piece (shift cut w) v = v) ↔ threshold ps ≤ cut := by
  induction ps with
  | nil => simp [threshold]
  | cons v vs ih => rw [List.forall_mem_cons,fixed pos,ih,threshold,Nat.max_le]

theorem limit (s : Split) (pos : 0 < w) :
    Fixed s w ↔ threshold (s.front++s.back) ≤ s.pos := complete pos _

theorem test (ps : List Piece) (i : Nat) (pos : 0 < w) :
    Fixed (Batch.gap ps i) w ↔ threshold ps ≤ (Batch.gap ps i).pos := by
  rw [limit _ pos,Batch.joined]

end RCompress.Container.Transport

namespace RCompress.Container.Transport
open Placement

def refs : Piece → List Ref
  | .content h _ _ => h.codec.refs
  | _ => []

theorem boundsOf {rs : List Ref} (ok : ∀ r ∈ rs, r.source.Valid) : need rs ≤ 2^63 := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp ok
    rw [need,Nat.max_le]
    refine ⟨?_,ih more⟩
    cases e : r.source <;> rw [e] at first <;>
      simp only [minimum,Source.Valid] at * <;> omega

theorem unit {v : Piece} (ok : Chunk.Writable v) :
    amount v ≤ 2^63 ∧ (refs v).length ≤ 16 := by
  cases v with
  | content h a xs =>
    obtain ⟨k,c⟩ := h
    have good := (Header.valid ok.1).1.2
    change c.Valid at good
    cases c with
    | shared n rs => exact ⟨boundsOf good.2.2, ref_bound good.2.1⟩
    | _ => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | _ => exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem work {ps : List Piece} (ok : ∀ v ∈ ps, Chunk.Writable v) :
    threshold ps ≤ 2^63 ∧ (ps.flatMap refs).length ≤ 16*ps.length := by
  induction ps with
  | nil => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | cons v vs ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp ok
    have := unit first
    have := ih more
    rw [threshold,List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem beyond {ps : List Piece} {i j w u : Nat} (lt : i < j)
    (wi : 0 < w) (wj : 0 < u) (ok : Fixed (Batch.gap ps j) u) :
    Fixed (Batch.gap ps i) w := by
  rw [test ps j wj] at ok
  exact (test ps i wi).mpr (Nat.le_trans ok (Trade.raised lt).1)

end RCompress.Container.Transport
