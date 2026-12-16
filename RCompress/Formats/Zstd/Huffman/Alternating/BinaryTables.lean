import RCompress.Formats.Zstd.Huffman.Alternating.WeightOptimum
import RCompress.Formats.Zstd.Huffman.Pairs.FlatWindow

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

namespace Balanced

def table : Description := ⟨5,[16,16]⟩

theorem eligiblePair (a : Pairs.Origin) : Eligible table (Pairs.weights a) := by
  have e := Pairs.explicit_count a
  refine ⟨by simp [table,Description.Valid,FSE.Fits,multiple],by omega,by omega,?_⟩
  intro x mem
  simp only [Pairs.weights,List.mem_append,List.mem_replicate] at mem
  have values : x = 0 ∨ x = 1 := by omega
  rcases values with rfl|rfl <;> decide

theorem unitFee {i x y : Nat} {code : Bits} (edge : (machine table).Edge i x y code) :
    code.length = 1 := by
  have widths : (machine table).cells.toList.all (fun c => c.interval.width == 1) := by
    decide +kernel
  obtain ⟨b,cell,_,wire⟩ := edge
  have mem : (⟨x,b⟩ : Cell) ∈ (machine table).cells.toList :=
    List.mem_of_getElem? (by rw [Array.getElem?_toList];exact cell)
  have eq : b.width = 1 := beq_iff_eq.mp (List.all_eq_true.mp widths _ mem)
  rw [(prefix_iff.mp wire).2,high_length,eq]

theorem cost {ws : List Nat} {i j : Nat} {code : Bits}
    (read : encodeDual (machine table) ws = some (i,j,code)) :
    code.length+2 = ws.length := by
  induction ws using encodeDual.induct generalizing i j code with
  | case1 | case2 => contradiction
  | case3 x y =>
    rw [encodeDual,finalPair] at read
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at read
    obtain ⟨_,_,_,_,_,_,eq⟩ := read
    split at eq
    · cases eq;rfl
    · cases eq
  | case4 x y z ws ih =>
    obtain ⟨_,_,_,step,edge,rfl⟩ := unwind (by simp) read
    have := ih step
    rw [List.length_append,unitFee edge,List.length_cons]
    omega

theorem exact (a : Pairs.Origin) :
    ∃ raw, Form table (Pairs.weights a) raw ∧ raw.length = (a.val+23)/8+4 := by
  have ok := eligiblePair a
  obtain ⟨data,enc⟩ := hasData ok
  have head : table.bytes.length = 2 := by rw [Description.bytes,pack_length];decide +kernel
  have body : data.length = (a.val+23)/8+1 := by
    obtain ⟨⟨_,_,_⟩,hit,eq⟩ := Option.bind_eq_some_iff.mp enc
    cases eq
    have fee := cost hit
    rw [Pairs.explicit_count] at fee
    simp only [Reverse.finish_size,List.length_append,high_length,
      show (machine table).log = 5 by rfl]
    omega
  refine ⟨_,⟨_,data,ok.1.emits,writeDuo_spec (build_size ..) ok.2.2.1 enc,
    by rw [List.length_append];omega,rfl⟩,?_⟩
  simp only [List.length_append,little_length]
  omega

end Balanced

end RCompress.Zstd.Huffman.Alternating
