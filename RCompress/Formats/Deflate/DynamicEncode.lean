import RCompress.Formats.Deflate.HeaderEncode

namespace RCompress.Deflate.Dynamic
open Wire PrefixCode LZ

/-- Complete, near-uniform codebooks covering every nonreserved code
    in the literal/length and distance alphabets. -/
def dense : Books where
  literals := List.replicate 226 8 ++ List.replicate 60 9
  distances := [4,4] ++ List.replicate 28 5
  left := by decide +kernel
  right := by decide +kernel

theorem dense_counts : CountsOK dense := by unfold CountsOK; decide +kernel
theorem dense_legal : Legal .complete dense.literals dense.distances := by decide +kernel

theorem dense_literal {s : Nat} (lt : s < 286) : dense.ll.active s := by
  change 0 < width dense.literals s
  have len : dense.literals.length = 286 := by decide +kernel
  have hi : s < dense.literals.length := by omega
  have mem := List.getElem_mem hi
  have all : dense.literals.all (· > 0) = true := by decide +kernel
  rw [width,List.getElem?_eq_getElem hi,Option.getD_some]
  exact of_decide_eq_true (List.all_eq_true.mp all _ mem)

theorem dense_distance {s : Nat} (lt : s < 30) : dense.dd.active s := by
  change 0 < width dense.distances s
  have len : dense.distances.length = 30 := by decide +kernel
  have hi : s < dense.distances.length := by omega
  have mem := List.getElem_mem hi
  have all : dense.distances.all (· > 0) = true := by decide +kernel
  rw [width,List.getElem?_eq_getElem hi,Option.getD_some]
  exact of_decide_eq_true (List.all_eq_true.mp all _ mem)

theorem dense_ready {h out : Bytes} {ts : List Token} (ok : Expands limits h ts out) :
    Ready dense.ll dense.dd ts := by
  induction ok with
  | nil => exact ⟨dense_literal (by decide), by simp⟩
  | @cons h t ts x y step _ ih =>
    refine ready_cons.mpr ⟨?_,ih⟩
    cases t with
    | lit b =>
      have : b.toNat < 256 := b.toNat_lt
      exact dense_literal (by omega)
    | copy d n =>
      have bounds : d ≤ 32768 ∧ 0 < n ∧ 3 ≤ n ∧ n ≤ 258 := step.1
      have pos := step.2.2.1
      have := length_range bounds.2.2.1 bounds.2.2.2
      exact ⟨bounds.2.2.1,bounds.2.2.2,pos,bounds.1,
        dense_literal (by omega),dense_distance (distance_range pos bounds.1)⟩

def denseHeader : Bits := (write .complete dense menu).getD []

theorem dense_header : HeaderSpec .complete dense denseHeader := by
  obtain ⟨bits,eq,valid⟩ := write_exists dense_counts dense_legal
  rwa [denseHeader,eq,Option.getD_some]

inductive Payload (rule : Rule) (h out : Bytes) : Bits → Prop where
  | block {b fields data} :
    HeaderSpec rule b fields → Compressed b.ll b.dd h out data →
    Payload rule h out (fields ++ data)

def readPayload (rule : Rule) (h : Bytes) (k : Nat) (bs : Bits) : Option (Bytes × Bits) := do
  let (b,r) ← readHeader rule bs
  readCompressed b.ll b.dd h k r

theorem payload_iff {rule : Rule} {h out : Bytes} {bs rest : Bits} {k : Nat} :
    readPayload rule h k bs = some (out,rest) ↔
      out.length ≤ k ∧ ∃ front, Payload rule h out front ∧ bs = front ++ rest := by
  constructor
  · intro e
    obtain ⟨⟨b,r⟩,first,second⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨_,header,rfl⟩ := header_iff.mp first
    obtain ⟨le,_,data,rfl⟩ := compressed_iff.mp second
    exact ⟨le,_,.block header data,(List.append_assoc ..).symm⟩
  · rintro ⟨le,_,spec,rfl⟩
    cases spec with
    | @block b fields data head compressed =>
      have r := (header_iff (bs := fields ++ (data ++ rest)) (rest := data ++ rest)).mpr
        ⟨_,head,rfl⟩
      rw [readPayload,List.append_assoc,r]
      exact compressed_iff.mpr ⟨le,_,compressed,rfl⟩

theorem dense_payload {ts : List Token} {h out : Bytes} (ok : Expands limits h ts out) :
    Payload .complete h out (denseHeader ++ body dense.ll dense.dd ts) :=
  .block dense_header ⟨ts,body_encoding.mpr ⟨dense_ready ok,rfl⟩,ok⟩

end RCompress.Deflate.Dynamic
