import RCompress.Prefix.ThresholdQuotient

namespace RCompress.PrefixCode.Threshold
open Numerals

/-- The next internal-node population cannot exceed the children
    of the current one. An empty tail is followed by leaves only. -/
def Path (p : Nat) : List Nat → Prop
  | [] => True
  | a :: xs => a ≤ 2*p ∧ Path a xs

def Legal (r p b : Nat) (xs : List Nat) : Prop :=
  xs.length = r ∧ Path p xs ∧ xs.sum ≤ b

def trace (ws : List Nat) (k : Nat) : Nat → List Nat
  | 0 => []
  | r+1 => openAt ws (k+1) :: trace ws (k+1) r

def profile (ws : List Nat) := trace ws 0 10

variable {ws : List Nat} {k r : Nat}

theorem trace_count (ws : List Nat) (k r : Nat) : (trace ws k r).length = r := by
  induction r generalizing k <;> simp [trace, *]

theorem trace_profile (ws : List Nat) : profile ws = levels.map (openAt ws) := by
  rfl

theorem trace_bound (ok : Full ws) (cap : k+r ≤ 10) :
    Path (openAt ws k) (trace ws k r) ∧
      2*openAt ws k + (trace ws k r).sum ≤ deep ws (k+1) := by
  induction r generalizing k with
  | zero =>
    exact ⟨trivial,population ok.1 ok.2.1 (by omega)⟩
  | succ r ih =>
    have count := children ok.1 (k := k) (by omega)
    obtain ⟨path,tail⟩ := ih (k := k+1) (by omega)
    simp only [trace,Path,List.sum_cons]
    rw [partition]
    exact ⟨⟨by omega,path⟩,by omega⟩

theorem legal (ok : Full ws) : Legal 10 1 254 (profile ws) := by
  obtain ⟨path,cap⟩ := trace_bound ok (k := 0) (r := 10) (by decide)
  have len : deep ws 1 ≤ 256 := Nat.le_trans List.countP_le_length ok.2.2
  have one : openAt ws 0 = 1 := rfl
  rw [one] at path cap
  rw [Nat.zero_add] at cap
  exact ⟨trace_count ..,path,by unfold profile; omega⟩

def widths (p k : Nat) : List Nat → List Nat
  | [] => List.replicate (2*p) (k+1)
  | a :: xs => List.replicate (2*p-a) (k+1) ++ widths a (k+1) xs

variable {xs : List Nat} {p : Nat}

theorem length_widths (path : Path p xs) (k : Nat) :
    (widths p k xs).length = 2*p + xs.sum := by
  induction xs generalizing p k with
  | nil => simp [widths]
  | cons a xs ih =>
    obtain ⟨cap,rest⟩ := path
    rw [widths,List.length_append,List.length_replicate,ih rest,List.sum_cons]
    omega

theorem range_widths {w : Nat} (mem : w ∈ widths p k xs) :
    k < w ∧ w ≤ k+xs.length+1 := by
  induction xs generalizing p k with
  | nil =>
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
    simp
  | cons a xs ih =>
    rw [widths] at mem
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp left
      simp
    · have := ih right
      rw [List.length_cons]
      omega

end RCompress.PrefixCode.Threshold
