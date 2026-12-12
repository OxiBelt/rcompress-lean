import RCompress.Algorithms.Pruning

/-!
A match can be checked against the input itself even when the source
overlaps the target. This implements a second, non-replaying selector.
-/
namespace RCompress.LZ

variable {p : Limits} {h s : Bytes} {d n : Nat}

def slice (h s : Bytes) (d n : Nat) : Bytes :=
  ((h ++ s).drop (h.length - d)).take n

theorem copy_slice (hd : 0 < d) (hv : d ≤ h.length) (hn : n ≤ s.length) :
    Copy h d (s.take n) ↔ s.take n = slice h s d n := by
  have len : (s.take n).length = n := by simp [Nat.min_eq_left hn]
  have read (i : Nat) (hi : i < n) :
      (h ++ s.take n)[h.length - d + i]? = (slice h s d n)[i]? := by
    rw [slice, List.getElem?_take_of_lt hi, List.getElem?_drop]
    have idx : h.length - d + i < (h ++ s.take n).length := by
      rw [List.length_append, len]
      omega
    calc
      _ = ((h ++ s.take n) ++ s.drop n)[h.length - d + i]? :=
        (List.getElem?_append_left idx).symm
      _ = _ := by rw [List.append_assoc, List.take_append_drop]
  constructor
  · intro c
    apply List.ext_getElem?
    intro i
    by_cases lt : i < n
    · exact (c.2.2 i (by omega)).trans (read i lt)
    · simp [slice, List.getElem?_take, lt]
  · intro eq
    refine ⟨hd, hv, ?_⟩
    intro i hi
    rw [read i (by omega), ← eq]

def matchTest (p : Limits) (h s : Bytes) (n d : Nat) : Bool :=
  decide (Range p d n ∧ 0 < d ∧ d ≤ h.length ∧ n ≤ s.length) &&
    (s.take n == slice h s d n)

theorem matchTest_iff : matchTest p h s n d = true ↔ Step p h (.copy d n) (s.take n) := by
  simp only [matchTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Step, List.length_take]
  constructor
  · rintro ⟨⟨r, hd, hv, hn⟩, eq⟩
    exact ⟨r, Nat.min_eq_left hn, (copy_slice hd hv hn).mpr eq⟩
  · rintro ⟨r, len, c⟩
    have hn : n ≤ s.length := by omega
    exact ⟨⟨r, c.1, c.2.1, hn⟩, (copy_slice c.1 c.2.1 hn).mp c⟩

theorem filter_distances (p : Limits) (h s : Bytes) (n : Nat) :
    (through (min p.window h.length)).filter (matchTest p h s n) = distances p h s n := by
  unfold distances
  congr 1
  funext d
  apply Bool.eq_iff_iff.mpr
  simp only [matchTest_iff, decide_eq_true_eq, step_iff]

/-- Prefix closure of a match, before imposing minimum match length. -/
theorem shorten {m : Nat} (c : Copy h d (s.take n)) (hn : n ≤ s.length) (le : m ≤ n) :
    Copy h d (s.take m) := by
  rw [copy_slice c.1 c.2.1 (Nat.le_trans le hn)]
  have eq := congrArg (List.take m) ((copy_slice c.1 c.2.1 hn).mp c)
  simpa only [slice, List.take_take, Nat.min_eq_left le] using eq

end RCompress.LZ
