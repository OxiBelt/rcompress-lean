import RCompress.Formats.Zstd.Huffman.FourEncode

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

abbrev Origin := Fin 241
def weights (a : Origin) := List.replicate a.val 0 ++ List.replicate 15 1
def widths (a : Origin) := List.replicate a.val 0 ++ List.replicate 16 4

theorem complete (a : Origin) : Complete (weights a) (widths a) 4 := by
  have bill : total (weights a) = 15 := by
    simp [total,weights,List.map_replicate,List.sum_replicate_nat,weightMass]
  refine ⟨by decide,by decide,by simp [weights];omega,by omega,by omega,1,
    by decide,by omega,?_,by simp,?_⟩
  · simp only [weights,List.mem_append,List.mem_replicate,List.mem_singleton]
    omega
  · simp only [widths,weights,List.map_append,List.map_replicate,List.map_singleton,
      List.append_assoc,show asWidth 4 0 = 0 by rfl,show asWidth 4 1 = 4 by rfl]
    rfl

def book (a : Origin) : Book := ⟨widths a,4,(complete a).capacity.1⟩

theorem transmitted {a : Origin} {data : Bytes} (wire : WeightSpec (weights a) data) :
    BookSpec (book a) data := ⟨_,wire,complete a⟩

theorem direct {a : Origin} (small : a.val ≤ 113) :
    BookSpec (book a) (directWeights (weights a)) := by
  apply transmitted
  apply direct_spec
  · simp [weights]
  · simp [weights];omega
  · simp only [weights,List.mem_append,List.mem_replicate]
    omega

theorem explicit_count (a : Origin) : (weights a).length = a.val+15 := by simp [weights]

theorem direct_length (a : Origin) :
    (directWeights (weights a)).length = 1+(a.val+16)/2 := by
  rw [directWeights,List.length_append,little_length,nibble_count,explicit_count]

theorem direct_limit (a : Origin) :
    (weights a).length ≤ 128 ↔ a.val ≤ 113 := by rw [explicit_count];omega

end RCompress.Zstd.Huffman.Pairs
