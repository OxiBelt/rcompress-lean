import RCompress.Formats.Zstd.Joint.LayoutFacts

namespace RCompress.Zstd.Joined.Stored.Compact.Layout

/-- A small sequence distance is retained directly. A large distance
    is represented by its gap to the horizon. -/
def fold (i : Nat) (a : Option Nat) :=
  let j := a.getD 0
  if j < 128 then j else 128 + (i/3-j)

def unroll (i k : Nat) : Option Nat :=
  some (if k < 128 then k else i/3-(k-128))

def quota (lo : Nat) := 129+(33536-lo)/3

variable {i j l c p : Nat}

theorem seq_large (pos : 0 < c) (hit : Kind.sequences.code (i/3) c = some j)
    (high : 128 ≤ j) : j + c = 32512 := by
  simp only [Kind.code,Nat.ne_of_gt pos,false_and,ite_false,Option.some.injEq,Pair.key,
    Kind.shape] at hit
  by_cases late : 32512 ≤ c+i/3 <;> by_cases early : 128 ≤ c+i/3 <;>
    simp [late,early] at hit <;> omega

theorem positive (pos : 0 < c) (i : Nat) :
    ∃ j, Kind.sequences.code (i/3) c = some j := by
  simp only [Kind.code,Nat.ne_of_gt pos,false_and,ite_false]
  exact ⟨_,rfl⟩

theorem invert (pos : 0 < c) (i : Nat) :
    unroll i (fold i (Kind.sequences.code (i/3) c)) = Kind.sequences.code (i/3) c := by
  obtain ⟨j,hit⟩ := positive pos i
  have within := Kind.limited hit
  rw [hit,unroll,fold]
  simp only [Option.getD_some,Option.some.injEq]
  split
  · rfl
  · split <;> omega

theorem late_budget (pos : 0 < c) (small : i+l+3*c ≤ 131072)
    (hit : Kind.sequences.code (i/3) c = some j) (high : 128 ≤ j) :
    l + 3*(i/3-j) ≤ 33536 := by
  have := Kind.limited hit
  have := seq_large pos hit high
  omega

theorem space (pos : 0 < c) (small : i+l+3*c ≤ 131072) (low : p ≤ l) :
    fold i (Kind.sequences.code (i/3) c) < quota p := by
  obtain ⟨j,hit⟩ := positive pos i
  rw [hit,fold,quota,Option.getD_some]
  split
  · omega
  next high =>
    have := late_budget pos small hit (Nat.le_of_not_gt high)
    omega

theorem distant (pos : 0 < c) (small : i+l+3*c ≤ 131072) (big : 33536 < l) :
    fold i (Kind.sequences.code (i/3) c) < 128 := by
  obtain ⟨j,hit⟩ := positive pos i
  rw [hit,fold,Option.getD_some]
  split
  · assumption
  next high =>
    have := late_budget pos small hit (Nat.le_of_not_gt high)
    omega

theorem literal (u : Bool) (hit : (litKind u).code i l = some j) (openFee : 0 < j) :
    l+j ≤ 4096 ∧ (32 < j → l+j = 4096) := by
  unfold Kind.code at hit
  split at hit
  next start =>
    split at hit
    · contradiction
    · cases hit;omega
  next normal =>
    cases hit
    have first : (litKind u).shape.first = 32 := by cases u <;> rfl
    have last : (litKind u).shape.stop = 4096 := by cases u <;> rfl
    simp only [Pair.key,first,last] at *
    split at openFee <;> split <;> try omega
    all_goals split at openFee <;> split <;> omega

end RCompress.Zstd.Joined.Stored.Compact.Layout
