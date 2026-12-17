import RCompress.Formats.Brotli.Segmentation.JointClassification

namespace RCompress.Brotli.Segment

namespace Joint

theorem everySingular {a b n : Nat} (p : Nat) (lo : 25 ≤ n)
    (small : a < 256) (short : b < 27) (x : collision 4 a) (y : collision 3 b) :
    PairAt p n a b :=
  (fixed p lo small short).mpr (.inl ⟨x,y⟩)

theorem impossible (p : Nat) : ¬ ∃ n, PairAt p n 145 21 := by
  rw [unrestricted p (by decide : 145 < 256) (by decide : 21 < 27)]
  decide +kernel

theorem lostPair (p : Nat) :
    (∃ xs : Bytes, xs.length = 27 ∧ summary (.shift p) xs = 145) ∧
    (∃ ys : Bytes, ys.length = 27 ∧ summary .ferment ys = 21) ∧
    ¬ PairAt p 27 145 21 := by
  refine ⟨?_,?_,fun hit => impossible p ⟨_,hit⟩⟩
  · rw [← classify,Segment.long (.shift p) 27 (by change 12 ≤ 27;decide)]
    rw [limitAt,width]
    simp only [Segment.saturated,List.mem_filter,List.mem_range,Bool.or_eq_true]
    exact ⟨by decide,.inl (by decide +kernel)⟩
  · rw [← classify,Segment.long .ferment 27 (by decide)]
    change 21 ∈ Segment.saturated 3 0
    simp only [Segment.saturated,List.mem_filter,List.mem_range,Bool.or_eq_true]
    exact ⟨by decide,.inr (by decide +kernel)⟩

theorem deficit {n : Nat} (lo : 25 ≤ n) :
    (states 4 n).length * (states 3 n).length = (target n).length + 129 := by
  have a : (states 4 n).length = 233 := Segment.size (.shift 0) n
    (by change 12 ≤ n;omega)
  have b : (states 3 n).length = 22 := Segment.size .ferment n
    (by change 6 ≤ n;omega)
  rw [a,b,constant lo]

theorem lost : (algebra 4).length * (algebra 3).length = (union 18).length + 408 := by
  rw [shiftLayers.2.2.1,fermentLayers.2.2.1,cycleCount.1]

end Joint

end RCompress.Brotli.Segment
