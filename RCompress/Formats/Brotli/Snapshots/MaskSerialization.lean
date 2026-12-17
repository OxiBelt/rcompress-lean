import RCompress.Formats.Brotli.Snapshots.SmallWeight
import RCompress.Formats.Brotli.Snapshots.DeferredRejection
import RCompress.Formats.Brotli.Snapshots.StandaloneMinimum
import RCompress.Core.Fields

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

open Wire

def weights := compile 31
def initial : State := (0,0)
theorem entryState : Valid initial := ⟨by decide,by decide⟩

def code (xs : Bytes) := (save weights initial xs).toNat
def widthOf (n : Nat) := bits (fast n).a

def encodeField (xs : Bytes) := low (widthOf xs.length) (code xs)

def readField (n : Nat) (field : Wire.Bits) : Option Pair :=
  if field.length = widthOf n then (traverse (get weights) n initial (value field)).1
  else none

theorem ready {n : Nat} (short : n ≤ 31) : Sound (get weights) n :=
  descend (packed (by decide : 31 ≤ 32)) short

theorem codeEq {xs : Bytes} (short : xs.length ≤ 31) :
    code xs = rank (get weights) initial xs :=
  lossless (by decide : 31 ≤ 32) short short entryState

theorem needs (n b : Nat) : widthOf n ≤ b ↔ mass n initial ≤ 2^b := by
  rw [widthOf,←fastRoot,width,totalEq]
  rfl

theorem fieldLimit {xs : Bytes} (short : xs.length ≤ 31) :
    code xs < 2^(widthOf xs.length) := by
  rw [codeEq short]
  exact Nat.lt_of_lt_of_le (fit (ready short) entryState) ((needs ..).mp (Nat.le_refl _))

theorem replay {xs : Bytes} (short : xs.length ≤ 31) :
    (traverse (get weights) xs.length initial (code xs)).1 = some (observe initial xs) := by
  rw [codeEq short]
  exact round (ready short) entryState

theorem fieldEq {xs : Bytes} (short : xs.length ≤ 31) :
    readField xs.length (encodeField xs) = some (observe initial xs) := by
  simp only [readField,encodeField,low_length,↓reduceIte,value_low (fieldLimit short),replay short]

theorem rejected {n : Nat} (short : n ≤ 31) (field : Wire.Bits) :
    readField n field = none ↔ field.length ≠ widthOf n ∨ mass n initial ≤ value field := by
  by_cases h : field.length = widthOf n
  · simp [readField,h,exactDomain (ready short) entryState]
  · simp [readField,h]

theorem widths {n : Nat} (h : n ≤ 31) : widthOf n ≤ 42 := by
  rw [needs]
  exact Nat.le_trans (initialBound h) (by decide)

end Ordinal

end RCompress.Brotli.Snapshots
