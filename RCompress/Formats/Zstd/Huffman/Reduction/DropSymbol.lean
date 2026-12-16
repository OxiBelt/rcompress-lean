import RCompress.Formats.Zstd.Huffman.Reduction.PriceSweep

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

theorem shorter {t : Table} {x : Nat} {ws : List Nat} {raw : Bytes}
    (size : t.cells.size = 2^t.log) (more : 2 ≤ ws.length) (h : DuoPayload t (x::ws) raw) :
    ∃ tail, DuoPayload t ws tail ∧ tail.length ≤ raw.length := by
  obtain ⟨lim,i,j,a,b,cs,p,q,ok,rfl⟩ := h
  rw [List.length_cons] at lim
  cases ok with
  | final => contradiction
  | @next _ _ k _ code rest _ _ step =>
    obtain ⟨_,reach⟩ := step.states
    rw [size] at reach
    refine ⟨_,⟨by omega,j,k,b,_,rest,q,prefix_iff.mpr ⟨reach,rfl⟩,step,rfl⟩,?_⟩
    simp only [Reverse.finish_size,List.length_append,(prefix_iff.mp p).2,high_length]
    omega

theorem trim {x : Nat} {ws : List Nat} {raw : Bytes}
    (more : 2 ≤ ws.length) (h : WeightSpec (x::ws) raw) :
    ∃ tail, WeightSpec ws tail ∧ tail.length ≤ raw.length := by
  rcases allMethods h with directCase|⟨d,form⟩
  · obtain ⟨⟨_,cap,valid⟩,len⟩ := directCase.price
    rw [List.length_cons] at cap
    have fresh := direct (ws := ws) ⟨by omega,by omega,(List.forall_mem_cons.mp valid).2⟩
    exact ⟨_,fresh.valid,by rw [fresh.price.2,len,bytesDirect,bytesDirect,List.length_cons];omega⟩
  obtain ⟨head,body,desc,payload,cap,rfl⟩ := form
  obtain ⟨small,reduced,le⟩ := shorter (build_size ..) more payload
  rw [List.length_append] at cap
  have next : Form d ws (little 1 (head++small).length ++ (head++small)) :=
    ⟨head,small,desc,reduced,by rw [List.length_append];omega,rfl⟩
  refine ⟨_,next.toWeights,?_⟩
  simp only [List.length_append,little_length]
  omega

end RCompress.Zstd.Huffman.Reduction
