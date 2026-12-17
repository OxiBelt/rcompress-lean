import RCompress.Formats.Brotli.Segmentation.ClippedRequests

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

def pattern (key : Nat) := masks (sample (source key))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem allPatterns :
    (∀ p : Fin 125, pattern (address p.val) = masks (sample p.val)) ∧
      (∀ i : Fin 60, address (source i.val) = i.val ∧ source i.val < 125) := by
  decide +kernel

theorem expand (c : Nat) : pattern (address c) = masks (sample c) := by
  have h := allPatterns.1 ⟨c%125,by omega⟩
  dsimp only at h
  rw [address_eq] at h
  exact h.trans (endFree c).symm

theorem recover {xs : Bytes} (len : xs.length = 4) :
    pattern (address (code xs)) = masks xs := by rw [expand,interiorEq len]

theorem denseMask {xs : Bytes} (len : xs.length = 4) (op : Rewrite)
    {q : Nat} (lo : q < Segment.width op) :
    inside (pattern (address (code xs))) op q = flags op q xs := by
  rw [recover len,interior len op lo]

theorem patternSet : ((List.range 60).map pattern).Nodup := by
  have cover : markBook ⊆ (List.range 60).map pattern := by
    intro x h
    obtain ⟨xs,len,rfl⟩ := (attainable (f := masks) (fun _ l => interiorEq l) x).mp h
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr (low _),recover len⟩
  by_cases yes : ((List.range 60).map pattern).Nodup
  · exact yes
  obtain ⟨ys,sub,smaller⟩ := spare yes
  have unique : markBook.Nodup := unique (samples.map masks)
  have le : markBook.length ≤ ys.length :=
    unique.length_le_of_subset (l₂ := ys) (fun _ h => sub (cover h))
  rw [markCount] at le
  rw [List.length_map,List.length_range] at smaller
  omega

theorem patternEq (a b : Nat) :
    address a = address b ↔ masks (sample a) = masks (sample b) := by
  rw [← expand,← expand]
  exact ⟨fun e => congrArg _ e,notRepeated (xs := List.range 60) (f := pattern) patternSet
    (List.mem_range.mpr (low _)) (List.mem_range.mpr (low _))⟩

end Tile

end RCompress.Brotli.Segment
