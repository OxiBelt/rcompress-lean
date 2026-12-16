import RCompress.Formats.Zstd.Huffman.Reduction.EndpointOracle

import RCompress.Spec.SparseRival

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

namespace Power

variable {m d : Nat} {ps : Distribution} {data : Bits}

theorem five (ok : Counts m ps data) (cap : 32 ≤ m) : 5 ≤ data.length := by
  have bound {x : Nat} {bs : Bits} (input : BoundedField (m+1) x bs) : 5 ≤ bs.length := by
    have gt : 5 ≤ (m+1).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    rw [numeric input,charge_eq]
    omega
  cases ok with
  | done => contradiction
  | nonzero _ _ code _ =>
    have := bound code
    rw [List.length_append];omega
  | skip _ code _ _ =>
    have := bound code
    rw [List.length_append,List.length_append];omega

theorem two {desc : Description} {h : Bytes} (ok : DescriptionSpec 6 12 desc h) :
    2 ≤ h.length := by
  obtain ⟨_,_,_,field,lo,_,_,_,counts,_,same⟩ := ok
  have floor := five counts (Nat.pow_le_pow_right (n := 2) (by decide) lo)
  have len := congrArg List.length same
  rw [unpack_length,List.length_append,List.length_append,field.1] at len
  omega

theorem updates {ks ws : List Nat} {i j : Nat}
    (ok : Dual (Sparse.machine d ks) i j data ws)
    (live : ∀ s ∈ ws, Sparse.Priced d ks s) : ws.length ≤ data.length+2 := by
  induction ok with
  | final => simp
  | next edge _ ih =>
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp live
    have := ih later
    have := first.positive
    rw [List.length_cons,List.length_append,first.edge edge]
    omega

theorem byteLower {head body : Bytes} {ws : List Nat}
    (h : DescriptionSpec 6 12 ⟨d,ps⟩ head) (power : Sparse.PowerTable d ps)
    (enc : DuoPayload (build d ps) ws body) (scope : ∀ x ∈ ws, x < 12) :
    2+(ws.length+8)/8+1 ≤ (head++body).length := by
  obtain ⟨ks,eq,valid⟩ := Sparse.admissible h power enc
  have hl := two h
  have pos : 5 ≤ d := h.valid.1
  subst ps
  obtain ⟨_,i,j,left,right,tail,p,q,steps,rfl⟩ := enc
  have floor := updates (d := d) (ks := ks) steps
    (fun s mem => Sparse.wanted valid (by omega) mem (scope s mem))
  have leftSize : left.length = d := by rw [← List.length_reverse];exact p.1
  have rightSize : right.length = d := by rw [← List.length_reverse];exact q.1
  rw [List.length_append,Reverse.finish_size,List.length_append,List.length_append]
  omega

end Power

end RCompress.Zstd.Huffman.Reduction
