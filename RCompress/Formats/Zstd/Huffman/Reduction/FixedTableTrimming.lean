import RCompress.Formats.Zstd.Huffman.Reduction.ThresholdWitnesses

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

variable {d : Description} {ws : List Nat} {raw : Bytes}

theorem trimTable {x : Nat} (more : 2 ≤ ws.length) (h : Form d (x::ws) raw) :
    ∃ tail, Form d ws tail ∧ tail.length ≤ raw.length := by
  obtain ⟨head,body,desc,payload,cap,rfl⟩ := h
  obtain ⟨bits,spell,le⟩ := shorter (build_size ..) more payload
  rw [List.length_append] at cap
  refine ⟨_,⟨_,_,desc,spell,by rw [List.length_append];omega,rfl⟩,?_⟩
  simp only [List.length_append,little_length]
  omega

theorem trimPrefix (extra : List Nat) (more : 2 ≤ ws.length) (h : Form d (extra++ws) raw) :
    ∃ tail, Form d ws tail ∧ tail.length ≤ raw.length := by
  induction extra generalizing raw with
  | nil => exact ⟨_,h,Nat.le_refl _⟩
  | cons x xs ih =>
    rw [List.cons_append] at h
    obtain ⟨_,next,bound⟩ := trimTable (by rw [List.length_append];omega) h
    obtain ⟨_,ok,le⟩ := ih next
    exact ⟨_,ok,Nat.le_trans le bound⟩

theorem inheritPrice {a b : Pairs.Origin} (lo : a.val ≤ b.val)
    {n : Nat} (hit : quote d (Pairs.weights b) = some n) :
    ∃ m ≤ n, quote d (Pairs.weights a) = some m := by
  obtain ⟨_,_,h,rfl⟩ := extract hit
  have eq : Pairs.weights b = List.replicate (b.val-a.val) 0 ++ Pairs.weights a := by
    rw [Pairs.weights,Pairs.weights,← List.append_assoc,List.replicate_append_replicate,
      Nat.sub_add_cancel lo]
  rw [eq] at h
  obtain ⟨_,valid,le⟩ := trimPrefix _ (by rw [Pairs.explicit_count];omega) h
  obtain ⟨m,e,best⟩ := quoted valid
  exact ⟨m,Nat.le_trans best le,e⟩

end RCompress.Zstd.Huffman.Reduction
