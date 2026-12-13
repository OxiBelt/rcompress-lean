import RCompress.Cost.StrandBound
import RCompress.Cost.PositionLimit
import RCompress.Cost.StreamBudget

namespace RCompress.Zstd.Huffman.WeightBound
open Wire FSE

theorem minimum {b : Book} {xs : Bytes} (ok : BookSpec b xs)
    (usesLast : 255 ≤ b.widths.length) : 6 ≤ xs.length := by
  obtain ⟨ws,wire,_,_,_,_,_,_,_,_,_,_,eq⟩ := ok
  rw [eq,List.length_map,List.length_append,List.length_singleton] at usesLast
  cases wire with
  | direct _ field _ =>
    have := (leField_iff.mp field).1
    rw [List.length_take] at usesLast;omega
  | @compressed n tag header body d ws short field len description bits =>
    have pay := payload description bits (by omega)
    have room := description.bound
    have count : 2 ≤ d.weights.length :=
      Nat.le_trans description.valid.2.2.2.2.1 (List.length_filter_le ..)
    unfold symbolBudget at room
    rw [List.length_append,List.length_append,field.1];omega

def bytes : Bytes := [5,0,126,0,98,4]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem flatRead :
    readWeights bytes = some (List.replicate 255 1,[]) := by decide +kernel

theorem flat : BookSpec Training.flat bytes := by
  obtain ⟨front,spec,eq⟩ := weights_iff.mp flatRead
  rw [List.append_nil] at eq
  rw [eq]
  exact ⟨_,spec,finish_iff.mp (by decide +kernel)⟩

theorem optimal {b : Book} {xs : Bytes} (ok : BookSpec b xs)
    (usesLast : 255 ≤ b.widths.length) : bytes.length ≤ xs.length := minimum ok usesLast

end RCompress.Zstd.Huffman.WeightBound
