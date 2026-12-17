import RCompress.Algorithms.Checkpoint.Variable.VisibilitySplit
import RCompress.Algorithms.Checkpoint.Variable.LengthInverse

namespace RCompress.LZ.Checkpoint.Variable
open Credit

def capacity (r : Nat) (ts : List Token) :=
  let s := (Credit.bill ts).seed
  let c := residual r ts
  if c ≤ s then 2^bits s r ts else count s (c-s)

def label (r : Nat) (ts : List Token) (h : Bytes) :=
  let s := (Credit.bill ts).seed
  let y := canonical r ts h
  if residual r ts ≤ s then code s r ts y else number s y

variable {p : Limits} {ts : List Token} {h g : Bytes} {r : Nat}

theorem sizeRange (low : (Credit.bill ts).seed ≤ h.length) (r : Nat) :
    (Credit.bill ts).seed ≤ (canonical r ts h).length ∧
    (canonical r ts h).length ≤ (Credit.bill ts).seed + (residual r ts-(Credit.bill ts).seed) := by
  rw [canonical,retain_length]
  omega

theorem bound (low : (Credit.bill ts).seed ≤ h.length) (r : Nat) :
    label r ts h < capacity r ts := by
  unfold label capacity
  dsimp only
  split
  · exact codeSpace ..
  · exact within (sizeRange low r).1 (sizeRange low r).2

theorem exactLabel (valid : Supported p ts)
    (a : (Credit.bill ts).seed ≤ h.length) (b : (Credit.bill ts).seed ≤ g.length) (r : Nat) :
    observe p r h ts = observe p r g ts ↔ label r ts h = label r ts g := by
  unfold label
  dsimp only
  split
  next small => exact sparseEq valid a b small
  next large =>
    rw [denseEq valid a b (by omega)]
    constructor
    · exact congrArg _
    · intro same
      have l := sizeRange a r
      have u := sizeRange b r
      rw [← inverse l.1 l.2,← inverse u.1 u.2,same]

end RCompress.LZ.Checkpoint.Variable
