import RCompress.Formats.Zstd.FSE.Description

namespace RCompress.Zstd.FSE.Sparse
open Wire

def phase : Nat → Nat
  | 0 => 0
  | n+1 => n%3+1

def next (p : Nat) := if p = 3 then 1 else p+1

def toll (n p : Nat) :=
  if p = 0 then (putBound (n+1) 1).length+2 else if p = 3 then 2 else 0

theorem fits (k : Nat) : phase k < 4 := by
  cases k <;> rw [phase] <;> omega

theorem bump (k : Nat) : phase (k+1) = next (phase k) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [phase,phase,next];split <;> omega

theorem skip (n : Nat) : (zeros n).length = 2*(n/3+1) := by
  rw [zeros]
  split
  · rw [low_length];omega
  next more =>
    rw [List.length_append,low_length,skip (n-3)];omega
termination_by n
decreasing_by omega

def lead (ps : Distribution) := phase (peel ps).1

theorem advance (ps : Distribution) : lead (0::ps) = next (lead ps) := by
  rw [lead,peel,ite_eq_left rfl];exact bump _

theorem zeroPrice (n : Nat) (ps : Distribution) :
    (putCounts n (0::ps)).length = (putCounts n ps).length + toll n (lead ps) := by
  rw [putCounts,ite_eq_left rfl,List.length_append,List.length_append,skip]
  cases ps with
  | nil =>
    simp [peel,putCounts,lead,phase,toll,Nat.add_comm]
  | cons p ps =>
    by_cases empty : p = 0
    · subst p
      rw [putCounts.eq_def n (0::ps)]
      simp only [↓reduceIte,List.length_append,skip]
      simp only [lead,peel,↓reduceIte,phase,toll]
      split
      · omega
      · split <;> omega
    · simp only [lead,peel,empty,↓reduceIte,phase,toll]
      omega

end RCompress.Zstd.FSE.Sparse
