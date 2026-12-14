import RCompress.Formats.Deflate.MemberScan
import RCompress.Formats.Deflate.InspectConcat
import RCompress.Formats.Deflate.Repack
import RCompress.Algorithms.JoinOptimal

namespace RCompress.Deflate.Collect
open Wire Splice LZ

def rawParts (fs : List Entry) := fs.flatMap Entry.segments
def chunks (fs : List Entry) := fs.map fun f =>
  Align.Chunk.mk f.segments (ceiling (lead f.segments))

def capacity (fs : List Entry) := fs.foldl (fun n f => max n f.distance) 0
def summary (fs : List Entry) := fs.foldl (fun a f => a.plus f.info) (Inspect.data [])

def mark (ps : List Piece) (msg : Bytes) (d : Nat) :=
  ∃ ts, Parts .complete ps ts ∧ Expands limits [] ts msg ∧ (Credit.bill ts).reach = d

variable {f : Entry} {fs : List Entry} {x y a : Bytes} {ps qs : List Piece} {d e : Nat}

theorem maxTail (p : Nat) (fs : List Entry) :
    fs.foldl (fun n f => max n f.distance) p = max p (capacity fs) := by
  induction fs generalizing p with
  | nil => simp [capacity]
  | cons f fs ih =>
    rw [List.foldl_cons,ih]
    have step : capacity (f::fs) = max f.distance (capacity fs) := by
      rw [capacity,List.foldl_cons,Nat.zero_max];exact ih _
    rw [step,Nat.max_assoc]

theorem maxStep (f : Entry) (fs : List Entry) :
    capacity (f::fs) = max f.distance (capacity fs) := by
  rw [capacity,List.foldl_cons,Nat.zero_max]
  exact maxTail _ _

theorem Series.fold (ok : Series fs x a) (prior : Bytes) :
    fs.foldl (fun t f => t.plus f.info) (Inspect.data prior) = Inspect.data (prior++x) := by
  induction ok generalizing prior with
  | empty => simp
  | cons first _ ih =>
    rw [List.foldl_cons,first.payload.1,Inspect.adds,ih,List.append_assoc]

theorem Series.info (ok : Series fs x a) : summary fs = Inspect.data x := ok.fold []

theorem mark.blank (ok : Parts .complete ps []) : mark ps [] 0 :=
  ⟨[],ok,.nil _,rfl⟩

theorem mark.merge (l : mark ps x d) (r : mark qs y e) :
    mark (ps++qs) (x++y) (max d e) := by
  obtain ⟨ts,p,left,rfl⟩ := l
  obtain ⟨us,q,right,rfl⟩ := r
  have after := Splice.prepend right x
  rw [List.append_nil] at after
  exact ⟨_,p.append q,expands_append.mpr ⟨_,_,left,after,rfl⟩,by rw [Credit.append];rfl⟩

theorem atom (ok : Verified f x a) : f.segments ≠ [] ∧ mark f.segments x f.distance := by
  obtain ⟨_,_,⟨pad,ts,layout,_,valid,rfl⟩,reach⟩ := ok.payload
  exact ⟨layout.nonempty,ts,layout.tokens,valid,reach.symm⟩

theorem Series.direct (ok : Series fs x a) : mark (rawParts fs) x (capacity fs) := by
  induction ok with
  | empty => exact mark.blank .nil
  | cons first _ ih =>
    rw [maxStep];exact (atom first).2.merge ih

theorem Series.chunked (ok : Series fs x a) : Align.Sources .complete 32768 (chunks fs) x := by
  induction ok with
  | empty => exact .empty
  | cons first _ ih =>
    obtain ⟨ne,ts,valid,exp,_⟩ := atom first
    exact .cons ne ⟨ts,valid,exp⟩ ih

theorem Series.laidOut (ok : Series fs x a) {mode : Align.Permit} {p : Nat} {v : Align.Bill}
    (plan : Align.Plan .complete mode p (chunks fs) ps v) :
    mark ps x (capacity fs) := by
  induction ok generalizing ps p v with
  | empty =>
    rw [chunks,List.map_nil] at plan
    cases plan with
    | finish filler => exact mark.blank filler
  | cons first _ ih =>
    rw [chunks,List.map_cons] at plan
    cases plan with
    | step filler _ next =>
      rw [maxStep]
      exact ((mark.blank filler).merge (atom first).2).merge (ih next)

end RCompress.Deflate.Collect
