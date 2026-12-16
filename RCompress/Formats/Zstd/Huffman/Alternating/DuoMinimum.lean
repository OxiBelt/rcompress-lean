import RCompress.Formats.Zstd.Huffman.Alternating.AlternatingGap

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

variable {t : Table} {ws : List Nat} {raw other : Bytes}

theorem existsDuo (alt : DuoPayload t ws other) (ready : ∀ s ∈ ws, t.Layout s)
    (size : t.cells.size = 2^t.log) : ∃ bytes, writeDuo t ws = some bytes := by
  obtain ⟨_,_,_,_,_,_,_,_,steps,_⟩ := alt
  obtain ⟨⟨a,b,x⟩,eq⟩ := dual_exists (length steps) ready size
  simp [writeDuo,eq]

theorem shortest (alt : DuoPayload t ws other) (ready : ∀ s ∈ ws, t.Layout s)
    (h : writeDuo t ws = some raw) :
    raw.length ≤ other.length ∧ (t.log ≤ 6 → other.length ≤ raw.length+1) := by
  obtain ⟨⟨i,j,code⟩,emit,done⟩ := Option.bind_eq_some_iff.mp h
  cases done
  obtain ⟨_,a,b,left,right,tail,p,q,steps,rfl⟩ := alt
  have le := gap steps ready emit
  have upper := reverseGap steps ready emit
  rw [Reverse.finish_size,Reverse.finish_size,(prefix_iff.mp p).2,(prefix_iff.mp q).2]
  simp only [List.length_append,high_length]
  omega

theorem range (a : DuoPayload t ws raw) (b : DuoPayload t ws other)
    (ready : ∀ s ∈ ws, t.Layout s) (size : t.cells.size = 2^t.log) (log : t.log ≤ 6) :
    raw.length ≤ other.length+1 := by
  obtain ⟨bytes,hit⟩ := existsDuo a ready size
  have l := (shortest a ready hit).2 log
  have r := (shortest b ready hit).1
  omega

end RCompress.Zstd.Huffman.Alternating
