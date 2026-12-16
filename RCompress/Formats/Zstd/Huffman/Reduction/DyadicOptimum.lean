import RCompress.Formats.Zstd.Huffman.Reduction.DyadicFloor

import RCompress.Cost.WeightOptimum

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

namespace Power

def baseline (a : Pairs.Origin) := (a.val+23)/8+4

theorem allLower {ws : List Nat} {raw : Bytes}
    (alt : Sparse.Rival ws raw) (live : ∀ x ∈ ws, x < 12) :
    min (bytesDirect ws) ((ws.length+8)/8+4) ≤ raw.length := by
  cases alt with
  | direct lo field len =>
    have h := (Direct.price ⟨_,_,_,lo,field,len,rfl,rfl⟩).2
    exact Nat.le_trans (Nat.min_le_left ..) (Nat.le_of_eq h.symm)
  | compressed size tag len header pow body =>
    have fee := byteLower header pow body live
    rw [List.length_append,tag.1]
    omega

theorem floor {a : Pairs.Origin} {raw : Bytes} (ok : Sparse.Rival (Pairs.weights a) raw) :
    baseline a ≤ raw.length := by
  have h := allLower ok (fun i hit => Nat.lt_trans ((input a).1 i hit) (by decide))
  rw [bytesDirect,Pairs.explicit_count] at h
  unfold baseline
  omega

theorem balanced : Sparse.PowerTable Balanced.table.log Balanced.table.weights := by
  intro x mem
  have eq : x = 16 := by simpa [Balanced.table] using mem
  subst x
  exact .inr (.inr ⟨1,by decide,by decide,rfl⟩)

theorem sharp (a : Pairs.Origin) :
    ∃ raw, Sparse.Rival (Pairs.weights a) raw ∧ raw.length = baseline a := by
  obtain ⟨raw,form,s⟩ := Balanced.exact a
  obtain ⟨h,b,desc,body,lim,rfl⟩ := form
  exact ⟨_,.compressed lim (leField_iff.mpr ⟨by omega,rfl⟩) rfl desc balanced body,s⟩

theorem existing (a : Pairs.Origin) :
    (Sparse.send true (Pairs.weights a)).length = baseline a := by
  have valid := Pairs.complete a
  have low := floor (Sparse.sound true valid).1
  obtain ⟨_,alt,eq⟩ := sharp a
  have hi := Sparse.optimal true valid alt
  simp only [↓reduceIte,Nat.add_zero] at hi
  omega

end Power

end RCompress.Zstd.Huffman.Reduction
