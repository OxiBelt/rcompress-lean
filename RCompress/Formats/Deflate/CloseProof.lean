import RCompress.Cost.OpenFront
import RCompress.Formats.Deflate.MeldBundle

namespace RCompress.Deflate.Allocate
open Collect Splice LZ Wire

variable {cap changed : Nat} {fs : List Entry} {f : Entry} {x bs pre wire : Bytes}

/-- Retain unconstrained final padding in addition to the exact
    tokens and maximum referenced distance. -/
def Complete (fs : List Entry) (x bs : Bytes) :=
  ∃ parts : List Piece, parts ≠ [] ∧ mark parts x (Collect.capacity fs) ∧
    ∃ pad, pad.length < 8 ∧ unpack bs = encode 0 parts ++ pad

theorem last (ok : Series [f] x bs) : Complete [f] x f.raw := by
  cases ok with
  | cons first tail =>
    cases tail
    obtain ⟨ne,trace⟩ := atom first
    obtain ⟨_,_,⟨pad,_,layout,short,_⟩,_⟩ := first.payload
    rw [List.append_nil]
    exact ⟨_,ne,by simpa [Collect.capacity] using trace,_,short,layout.consumed⟩

theorem close (ok : Open cap fs pre changed) (valid : Series (fs++[f]) x bs) :
    Complete (fs++[f]) x (pre++f.raw) := by
  induction ok generalizing x bs with
  | done => exact last valid
  | @step head fs pad out n legal _ ih =>
    rw [List.cons_append] at valid ⊢
    cases valid with
    | cons first more =>
      obtain ⟨ps,live,trace,hint,short,eq⟩ := ih more
      have left := (atom first).2.merge (mark.blank legal.blocks)
      rw [List.append_nil,Nat.max_zero] at left
      rw [Complete,maxStep,List.append_assoc]
      exact ⟨_,by simp [live],left.merge trace,hint,short,Align.graft legal.aligned live eq⟩

theorem Complete.encodes (ok : Complete fs x wire) : Encoded fs x wire := by
  obtain ⟨_,ne,⟨ts,proof,run,limit⟩,pad,short,eq⟩ := ok
  exact ⟨ts,⟨_,pad,proof.valid ne 0,short,eq⟩,run,limit⟩

theorem supported (ok : Series fs x bs) : Inputs fs := by
  induction ok with
  | empty => exact fun _ e => by contradiction
  | cons first _ ih =>
    exact List.forall_mem_cons.mpr ⟨⟨_,first.payload⟩,ih⟩

theorem init (ok : Series (fs++[f]) x bs) : Inputs fs :=
  (List.forall_mem_append.mp (supported ok)).1

end RCompress.Deflate.Allocate
