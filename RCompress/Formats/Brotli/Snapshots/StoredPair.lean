import RCompress.Formats.Brotli.Snapshots.MaskSerialization

import RCompress.Core.NarrowValues

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

structure Payload where
  count : Nat
  fields : Wire.Narrow.Segment

def pack (words : List Bytes) : Payload :=
  ⟨words.length,Wire.Narrow.compress (words.map code)⟩

def Payload.load (p : Payload) (i n : Nat) : Option Pair :=
  if i < p.count then (traverse (get weights) n initial (p.fields.get i)).1 else none

theorem atWord {words : List Bytes} {i : Nat} {xs : Bytes}
    (hit : words[i]? = some xs) (short : xs.length ≤ 31) :
    (pack words).load i xs.length = some (observe initial xs) := by
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  have live : i < (words.map code).length := by simpa
  simp only [Payload.load,pack,h,↓reduceIte,Wire.Narrow.at_index live,List.getElem_map,replay short]

theorem missing {words : List Bytes} {i : Nat} (h : words[i]? = none) (n : Nat) :
    (pack words).load i n = none := by
  have bound := List.getElem?_eq_none_iff.mp h
  simp [Payload.load,pack,Nat.not_lt.mpr bound]

theorem bytes (ws : List Bytes) :
    (pack ws).fields.bytes.size = ((pack ws).fields.stride*ws.length+7)/8 := by
  simp only [pack,Wire.Narrow.length,List.length_map]
  rfl

theorem stride {ws : List Bytes} {n : Nat} (lengths : ∀ xs ∈ ws, xs.length ≤ n)
    (bound : n ≤ 31) : (pack ws).fields.stride ≤ widthOf n := by
  apply Wire.Narrow.minimum.mpr
  intro x h
  obtain ⟨xs,hit,rfl⟩ := List.mem_map.mp h
  have le := lengths _ hit
  have small := Nat.le_trans le bound
  rw [codeEq small]
  exact Nat.lt_of_lt_of_le (fit (ready small) entryState)
    (Nat.le_trans (monotone initial le) ((needs ..).mp (Nat.le_refl _)))

theorem six {w : Nat} (le : w ≤ 42) (i : Nat) : Wire.IndexBits.needed (w*i) w ≤ 6 := by
  by_cases h : w = 42
  · subst w;unfold Wire.IndexBits.needed;omega
  · unfold Wire.IndexBits.needed;omega

theorem tight : Wire.IndexBits.needed (42*3) 42 = 6 ∧ Wire.IndexBits.needed 7 42 = 7 :=
  by decide +kernel

theorem bounds {ws : List Bytes} (short : ∀ xs ∈ ws, xs.length ≤ 31) (i : Nat) :
    let p := pack ws
    p.fields.bytes.size ≤ (42*ws.length+7)/8 ∧
    Wire.IndexBits.needed (p.fields.stride*i) p.fields.stride ≤ 6 := by
  have h := Nat.le_trans (stride short (Nat.le_refl _)) (widths (Nat.le_refl 31))
  have mul := Nat.mul_le_mul_right ws.length h
  simp only [bytes]
  exact ⟨by omega,six h i⟩

end Ordinal

end RCompress.Brotli.Snapshots
