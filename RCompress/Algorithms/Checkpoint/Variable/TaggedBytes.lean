import RCompress.Spec.LZ

namespace RCompress.LZ.Checkpoint.Variable

/-- Full payloads carry a clear tag. Short ones have a nonzero
    delimiter between leading padding and arbitrary payload bytes. -/
structure Packet where
  tagged : Bool
  body : Bytes
  deriving Repr,BEq,DecidableEq

def mark (c : Nat) (x : Bytes) : Packet :=
  if x.length = c then ⟨false,x⟩
  else ⟨true,List.replicate (c-x.length-1) 0 ++ 1::x⟩

def absent (c : Nat) : Packet := ⟨true,List.replicate c 0⟩

def seek : Bytes → Option Bytes
  | [] => none
  | b::bs => if b = 0 then seek bs else if b = 1 then some bs else none

def split (z : Packet) : Option Bytes :=
  if z.tagged then seek z.body else some z.body

theorem skipZeros (n : Nat) (xs : Bytes) :
    seek (List.replicate n 0 ++ xs) = seek xs := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,seek,ite_eq_left rfl,ih]

theorem markInverse (c : Nat) (x : Bytes) : split (mark c x) = some x := by
  rw [mark]
  split
  · rfl
  · simp only [split,skipZeros];rfl

theorem lengthMark {c : Nat} {x : Bytes} (ok : x.length ≤ c) :
    (mark c x).body.length = c := by
  rw [mark];split <;> simp only [List.length_append,List.length_replicate,List.length_cons] <;> omega

theorem noBytes (c : Nat) : split (absent c) = none := by
  have eq := skipZeros c []
  simpa [absent,split,seek] using eq

theorem strict (c : Nat) (x : Bytes) : absent c ≠ mark c x := by
  intro eq
  have same := congrArg split eq
  rw [markInverse,noBytes] at same
  contradiction

end RCompress.LZ.Checkpoint.Variable
