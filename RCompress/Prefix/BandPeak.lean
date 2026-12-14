import RCompress.Prefix.FlatCounts
import RCompress.Prefix.CountLookup

namespace RCompress.PrefixCode.Threshold.Slice.Packed
open Enumerate Wire

theorem mono_sum {f g : Nat → Nat} (le : ∀ a, f a ≤ g a) (k : Nat) :
    prefixSum f k ≤ prefixSum g k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.add_le_add ih (le _)

theorem mono_count {b c : Nat} (le : b ≤ c) (r p : Nat) : count r p b ≤ count r p c := by
  induction r generalizing p b c with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [count,count]
    refine Nat.le_trans (monotone (by omega : min b (2*p)+1 ≤ min c (2*p)+1)) ?_
    exact mono_sum (fun _ => ih (by omega) _) _

theorem mono_price {b c : Nat} (le : b ≤ c) (r x : Nat) : price r b x ≤ price r c x :=
  mono_sum (fun _ => mono_count (by omega) _ _) _

variable {B w j x : Nat}

def peakValue (B j x : Nat) :=
  Series.digit (Series.upto (Series.layer (9-j)) (x-1)) (hi B j x)

def lineWidth (B j x : Nat) :=
  if span B j x = 0 then 0 else Narrow.space (peakValue B j x)

theorem peak_eq (cap : B ≤ 254) (pos : 0 < x) (live : 0 < span B j x) :
    peakValue B j x = price (9-j) (hi B j x) x := by
  have le : hi B j x ≤ 254 := Nat.le_trans (Nat.sub_le ..) cap
  have room : 9-j+1 ≤ 10 := by omega
  have fits : x-1 ≤ hi B j x := by unfold span lo at live; omega
  rw [peakValue,Series.prefix_correct room (Series.correct (by omega)),
    Series.read le (fun _ lt => Series.sum_small room _ lt),Series.partialSum,
    Nat.min_eq_right fits,Nat.sub_add_cancel pos]
  rfl

theorem values_eq (cap : Covers B w) (early : j < 8) (pos : 0 < x)
    (high : x ≤ ceiling j) :
    values (band (Cache.build 10) B w j x) =
      (List.range (span B j x)).map fun i => price (9-j) (lo B j x+i) x := by
  rw [values,band,List.toList_toArray,List.map_map]
  apply List.map_congr_left
  intro i mem
  have live := all pos (Nat.le_trans high (Nat.min_le_right ..)) (B := B)
    (List.mem_range.mp mem)
  simp only [Function.comp_def,BitVec.toNat_ofNat]
  rw [Cache.prefix_eq (by decide) (by omega) (Nat.le_trans live.1 cap.1)
    (Nat.le_succ_of_le live.2.1)]
  exact Nat.mod_eq_of_lt (cap.2 _ _ _ live (by omega))

theorem line_exact (cap : Covers B w) (early : j < 8) (pos : 0 < x)
    (high : x ≤ ceiling j) :
    Narrow.width (values (band (Cache.build 10) B w j x)) = lineWidth B j x := by
  rw [values_eq cap early pos high,lineWidth]
  split
  next zero => simp [zero,Narrow.width]
  next ne =>
    have live : 0 < span B j x := by omega
    rw [peak_eq cap.1 pos live]
    apply Nat.le_antisymm
    · apply Narrow.minimum.mpr
      intro y here
      obtain ⟨i,mem,rfl⟩ := List.mem_map.mp here
      have := List.mem_range.mp mem
      unfold span at this
      exact Nat.lt_of_le_of_lt (mono_price (by omega) _ _)
        (Narrow.space_iff.mp (Nat.le_refl _))
    · apply Narrow.space_iff.mpr
      apply Narrow.fits
      apply List.mem_map.mpr
      have len : lo B j x ≤ hi B j x := by unfold span at live; omega
      refine ⟨hi B j x-lo B j x,List.mem_range.mpr (by unfold span; omega),?_⟩
      rw [Nat.add_sub_of_le len]

end RCompress.PrefixCode.Threshold.Slice.Packed
