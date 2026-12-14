import RCompress.Prefix.SliceTail
import RCompress.Prefix.PackedCounts

namespace RCompress.PrefixCode.Threshold.Slice
open Enumerate

abbrev Table (w : Nat) := Array (Array (Array (BitVec w)))

def ceiling (j : Nat) := min 128 (2^(j+1))

def band (t : Cache.Cache) (B w j x : Nat) :=
  ((List.range (span B j x)).map fun i =>
    BitVec.ofNat w (Cache.before t (9-j) (lo B j x + i) x)).toArray

def makeRow (t : Cache.Cache) (B w j : Nat) :=
  ((List.range (ceiling j-1)).map fun i => band t B w j (i+2)).toArray

def make (t : Cache.Cache) (B w : Nat) :=
  ((List.range 8).map (makeRow t B w)).toArray

variable {B w j x b : Nat}

def lookup (t : Table w) (B j b x : Nat) : Nat :=
  if x ≤ 1 then x
  else if j = 9 then x
  else if j = 8 then ramp b x
  else
    let level := t[j]?.getD #[]
    let data := level[x-2]?.getD #[]
    (data[b-lo B j x]?.getD 0).toNat

theorem limit (cap : B ≤ 254) (early : j < 8) (ok : Ready B j b x) :
    x ≤ ceiling j := by
  obtain ⟨le,bound,reach⟩ := ok
  obtain ⟨pow,low,_⟩ := bounds reach
  rw [ceiling]
  by_cases small : j < 7
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ 7 by omega)
    omega
  · by_cases fits : x ≤ 128
    · omega
    · have := lower j (show 128 ≤ x by omega)
      rw [show j = 7 by omega,show least 7 128 = 127 by decide] at this
      rw [show j = 7 by omega] at low
      omega

theorem zero_parent (r b : Nat) : count r 0 b = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [count,prefixSum,ih]

theorem tiny (r b : Nat) (le : x ≤ 1) : price r b x = x := by
  rcases x with _ | _ | k
  · rfl
  · simp [price,prefixSum,zero_parent]
  · omega

def Covers (B w : Nat) := B ≤ 254 ∧
  ∀ j b x, Ready B j b x → j ≤ 9 → price (9-j) b x < 2^w

theorem covers_all : Covers 254 36 :=
  ⟨by decide,fun _ _ _ ok le => full_bits ok le⟩

theorem covers_direct : Covers 127 32 :=
  ⟨by decide,fun _ _ _ ok le => direct_bits ok le⟩

theorem lookup_eq (cap : Covers B w) (level : j ≤ 9) (ok : Ready B j b x) :
    lookup (make (Cache.build 10) B w) B j b x = price (9-j) b x := by
  rw [lookup]
  split
  next small => exact (tiny _ _ small).symm
  next big =>
    split
    next eq => subst j; exact (last ..).symm
    next =>
      split
      next eq => subst j; exact two (Nat.le_succ_of_le ok.2.1)
      next =>
        have early : j < 8 := by omega
        have high := limit cap.1 early ok
        have side := index (by omega : 0 < x) ok
        simp only [make,List.getElem?_toArray,List.getElem?_map,List.getElem?_range early,
          Option.map_some,Option.getD_some,makeRow]
        rw [List.getElem?_range (by omega : x-2 < ceiling j-1)]
        simp only [Option.map_some,Option.getD_some,band,List.getElem?_toArray,
          List.getElem?_map,show x-2+2 = x by omega,List.getElem?_range side,BitVec.toNat_ofNat]
        have min := ((interval (by omega : 0 < x)).mp ok).2.1
        rw [Nat.add_sub_of_le min,Cache.prefix_eq (by decide) (by omega)
          (Nat.le_trans ok.1 cap.1) (Nat.le_succ_of_le ok.2.1)]
        exact Nat.mod_eq_of_lt (cap.2 _ _ _ ok level)

end RCompress.PrefixCode.Threshold.Slice
