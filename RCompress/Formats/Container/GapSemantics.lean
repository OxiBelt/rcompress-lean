import RCompress.Formats.Container.ChannelCuts
import RCompress.Formats.Container.SpellingFrontier
import RCompress.Experiments.Archive
import RCompress.Experiments.DirectoryInputs

namespace RCompress.Container.Transport
open Placement Builder

/-- The relocation acts trivially on every supplied source header. -/
def Fixed (s : Split) (w : Nat) :=
  ∀ v ∈ s.front++s.back, piece (shift s.pos w) v = v

def payload (p : Policy) (spec : Brotli.Standard) (k : Nat) (ps : List Piece) :=
  finish p spec k (rows ps)

theorem bounds (i : Nat) (ps : List Piece) (x : Located)
    (mem : x ∈ locate i (core ps)) :
    i ≤ x.offset ∧ x.offset < endOffset i (core ps) ∧ x.chunk.value ∈ ps := by
  induction ps generalizing i with
  | nil => contradiction
  | cons v vs ih =>
    change x ∈ (Located.mk i (Chunk.make v) :: locate (i+(Chunk.make v).size) (core vs)) at mem
    rcases List.mem_cons.mp mem with rfl|later
    · have pos := (Wire.Varint.put_spec v.put.length).bounds.1
      refine ⟨Nat.le_refl _,?_,List.mem_cons_self⟩
      simp only [core,endOffset,List.map_cons,List.sum_cons,Chunk.make,Chunk.size];omega
    · obtain ⟨low,high,val⟩ := ih _ later
      refine ⟨by omega,?_,List.mem_cons_of_mem _ val⟩
      simp only [core,endOffset,List.map_cons,List.sum_cons] at high ⊢
      omega

theorem parts {s : Split} {w : Nat} (stable : Fixed s w) :
    s.left.map (located (shift s.pos w)) = s.left ∧
    s.right.map (located (shift s.pos w)) = s.right.map (slide w) := by
  constructor
  · refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
    intro x mem
    rw [Split.left,rows,offsets_eq] at mem
    obtain ⟨_,early,inside⟩ := bounds _ _ _ mem
    have ok := stable x.chunk.value (List.mem_append_left _ inside)
    rw [located,ok,shift,ite_eq_left (show x.offset < s.pos from early)]
    rfl
  · refine List.map_congr_left ?_
    intro x mem
    obtain ⟨late,_,inside⟩ := bounds s.pos s.back _ mem
    have ok := stable x.chunk.value (List.mem_append_right _ inside)
    rw [located,ok,shift,ite_eq_right (by omega)]
    rfl

theorem execution (p : Policy) (spec : Brotli.Standard) (k : Nat) (s : Split)
    (a : Joint.Spelling) (ok : Fixed s a.index.size) :
    finish p spec k (a.record s p.profile).entries =
      if barrier s.right then none
      else (payload p spec k (s.front++s.back)).map (publish (shift s.pos a.index.size)) := by
  have ⟨pre,post⟩ := parts ok
  have eq := transferred p spec k (increasing s.pos a.index.size) s.left s.right
    (a := a.first s) (b := a.last s) (d := a.dir) (f := a.footer) rfl rfl
  rw [pre,post] at eq
  rw [Joint.Spelling.entries,payload,Batch.divide]
  exact eq

end RCompress.Container.Transport

namespace RCompress.Container.Transport
open Placement Builder RCompress.Container.Stream

variable {p : Policy} {spec : Brotli.Standard} {k cap : Nat}
    {s : Split} {parts : List Bytes} {a : Joint.Spelling}

theorem readFile (spec : Brotli.Standard) (k : Nat) {f : Frame}
    (ok : Structure p.profile f parts.flatten) (fit : Admitted cap f.chunks) :
    Extraction.decode p spec k cap parts = finish p spec k f.entries := by
  apply Option.ext
  rintro ⟨arch,j⟩
  rw [Extraction.accepted,finish_iff]
  constructor
  · rintro ⟨g,t,good,_,run,endAt,report⟩
    have eq := Option.some.inj ((Frame.parse_iff.mpr ok.1).symm.trans
      (Frame.parse_iff.mpr good.1))
    cases eq
    exact ⟨t,run,endAt,report⟩
  · rintro ⟨t,run,endAt,report⟩
    exact ⟨_,t,ok,fit,run,endAt,report⟩

theorem inserted (guarded : Bool) (spec : Brotli.Standard) (k : Nat)
    (ok : a.Legal s p.profile) (fit : Admitted cap (a.record s p.profile).chunks)
    (stable : Fixed s a.index.size) (wire : parts.flatten = a.bytes s p.profile) :
    Packed.decode guarded p spec k cap parts =
      if barrier s.right then none
      else (payload p spec k (s.front++s.back)).map (publish (shift s.pos a.index.size)) := by
  have good : Structure p.profile (a.record s p.profile) parts.flatten :=
    by rw [wire];exact ok.2.2
  rw [Packed.equivalent,readFile spec k good fit,execution p spec k s a stable]

theorem all (guarded : Bool) (spec : Brotli.Standard) (k : Nat)
    (ok : a.Legal s p.profile) (stable : Fixed s a.index.size)
    (wire : parts.flatten = a.bytes s p.profile) :
    Packed.decode guarded p spec k full parts =
      if barrier s.right then none
      else (payload p spec k (s.front++s.back)).map (publish (shift s.pos a.index.size)) := by
  obtain ⟨_,_,seq,_⟩ := ok.2.2.1
  exact inserted guarded spec k ok (unrestricted seq) stable wire

end RCompress.Container.Transport

namespace RCompress.Container.Transport
open Placement RCompress.Container.Stream

theorem invariant (xs : List Located) (w : Nat) :
    barrier (xs.map (slide w)) = barrier xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,barrier,barrier,ih]
    rfl

/-- A broken continuation is impossible even if a stale reference
    would have selected a different dictionary later in the file. -/
theorem refusal {p : Policy} (spec : Brotli.Standard) (k cap : Nat)
    (guarded : Bool) {s : Split} {a : Joint.Spelling} {parts : List Bytes}
    (ok : a.Legal s p.profile) (bad : barrier s.right)
    (wire : parts.flatten = a.bytes s p.profile) :
    Packed.decode guarded p spec k cap parts = none := by
  have impossible : finish p spec k (a.record s p.profile).entries = none := by
    rw [Joint.Spelling.entries,cuts _ _ _ _ _ (d := a.dir) (f := a.footer) rfl rfl,
      Joint.Spelling.moved,invariant,bad,ite_eq_left rfl]
  cases h : Packed.decode guarded p spec k cap parts with
  | none => rfl
  | some pair =>
    obtain ⟨arch,j⟩ := pair
    obtain ⟨f,t,struct,_,run,endAt,report⟩ := (Packed.accepted ..).mp h
    have parsed := Frame.parse_iff.mpr struct.1
    rw [wire,Frame.parse_iff.mpr ok.2.2.1] at parsed
    cases parsed
    have yes := finish_iff.mpr ⟨_,run,endAt,report⟩
    rw [impossible] at yes
    contradiction

end RCompress.Container.Transport
