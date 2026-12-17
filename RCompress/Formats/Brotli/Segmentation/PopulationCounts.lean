import RCompress.Formats.Brotli.Segmentation.PairedGraphs

namespace RCompress.Brotli.Segment

namespace Joint

theorem halves (r s m : Nat) :
    (support (r+s) m).length =
      (support r (m%2^r)).length+(support s (m >>> r)).length := by
  rw [support,List.range_add,List.filter_append,List.length_append,List.filter_map,List.length_map]
  congr 1
  · apply congrArg List.length
    apply List.filter_congr
    intro i mem
    simp [Nat.testBit_mod_two_pow,List.mem_range.mp mem]
  · simp [support,Function.comp_def,Nat.testBit_shiftRight]

/-- Count the low 2^h bits in a balanced tree of shrinking integers. -/
def weight : Nat → Nat → Nat
  | 0,m => m%2
  | h+1,m =>
    let r := 2^h
    weight h (m%2^r) + weight h (m >>> r)

theorem exactWeight (h m : Nat) : weight h m = (support (2^h) m).length := by
  induction h generalizing m with
  | zero =>
    simp only [Nat.pow_zero,weight,support]
    change _ = ([0].filter (m.testBit ·)).length
    rw [List.filter_cons]
    simp only [Nat.testBit_zero]
    split <;> simp_all <;> omega
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_two,halves,weight]
    simp only [ih]

theorem trim {m : Nat} (ok : Within m) (n : Nat) (room : cap ≤ n) :
    support n m = support cap m := by
  have eq : n = cap+(n-cap) := by omega
  rw [eq,support,List.range_add,List.filter_append,List.filter_map]
  have gone : List.filter ((m.testBit ·) ∘ (fun i => cap+i)) (List.range (n-cap)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i _ hit
    have h := ok (cap+i) hit
    omega
  rw [gone,List.map_nil,List.append_nil];rfl

theorem layerSize (n : Nat) : weight 13 (front n) = (target n).length := by
  have ok : Within (front n) := fun i h => small ((frontier n i).mp h)
  rw [exactWeight,trim ok _ (by decide)]
  rfl

theorem seenSize (n : Nat) : weight 13 (cumulative n) = (union n).length := by
  have ok : Within (cumulative n) := by
    intro i h
    obtain ⟨_,_,yes⟩ := (ever n i).mp h
    exact small yes
  rw [exactWeight,trim ok _ (by decide)]
  rfl

end Joint

end RCompress.Brotli.Segment
