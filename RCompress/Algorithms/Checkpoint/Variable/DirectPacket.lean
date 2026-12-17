import RCompress.Algorithms.Checkpoint.Variable.TaggedBytes
import RCompress.Algorithms.Checkpoint.Variable.CanonicalBase
import RCompress.Algorithms.Checkpoint.SparseCheckpoint

namespace RCompress.LZ.Checkpoint.Variable
open Credit

def cells (r : Nat) (ts : List Token) (d : Nat) :=
  if residual r ts ≤ d then (addresses d r ts).length else residual r ts

def emit (r : Nat) (ts : List Token) (d : Nat) (h : Bytes) : Packet :=
  if d ≤ h.length then
    let g := canonical r ts h
    if residual r ts ≤ d then ⟨false,key d r ts g⟩ else mark (residual r ts) g
  else absent (cells r ts d)

def fetch (r : Nat) (ts : List Token) (d : Nat) (z : Packet) : Option Bytes :=
  if residual r ts ≤ d then
    if z.tagged then none else some (rebuild d r ts z.body)
  else Variable.split z

variable {p : Limits} {ts : List Token} {h : Bytes} {r d : Nat}

theorem missing (miss : h.length < d) (r : Nat) (ts : List Token) :
    fetch r ts d (emit r ts d h) = none := by
  rw [emit,ite_eq_right (Nat.not_le_of_gt miss),fetch]
  split
  · rfl
  · exact noBytes _

theorem packetOutcome (valid : Supported p ts) (a : (Credit.bill ts).seed ≤ h.length)
    (r : Nat) :
    let d := (Credit.bill ts).seed
    ∃ g, fetch r ts d (emit r ts d h) = some g ∧ observe p r h ts = observe p r g ts := by
  dsimp only
  have same := (normalize valid a r).1
  rw [emit,ite_eq_left a,fetch]
  dsimp only
  split
  next small =>
    let g := canonical r ts h
    have len : g.length = (Credit.bill ts).seed := narrow small a
    obtain ⟨x,ok⟩ := canRun valid (Nat.le_of_eq len.symm)
    have keep := Checkpoint.restore ok r
    rw [len] at keep
    refine ⟨_,rfl,same.trans ?_⟩
    rw [keep]
    change observe p r g ts = _
    rw [observe,decode_iff.mpr ok];rfl
  next large =>
    exact ⟨_,markInverse _ _,same⟩

end RCompress.LZ.Checkpoint.Variable
