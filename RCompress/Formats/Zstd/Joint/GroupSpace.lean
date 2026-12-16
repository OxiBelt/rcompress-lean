import RCompress.Formats.Zstd.Joint.GroupRank

namespace RCompress.Zstd.Joined.Stored.Compact.Layout

def start (w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => start w k + (bounds w k).volume

def total (w : Nat) := start w (groups w)

def placeRank (w : Nat) (q : Place) :=
  start w q.group + (bounds w q.group).rank q.data

def Inside (w g z : Nat) := start w g ≤ z ∧ z < start w (g+1)

variable {w g q n : Nat} {a : Place}

theorem monotone (w : Nat) (le : g ≤ q) : start w g ≤ start w q := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [start]
    exact Nat.le_trans ih (Nat.le_add_right ..)

theorem inside (ok : a.Valid w) : Inside w a.group (placeRank w a) := by
  refine ⟨Nat.le_add_right ..,?_⟩
  rw [start,placeRank]
  exact Nat.add_lt_add_left (Fields.inside ok.2) _

theorem bounded (ok : a.Valid w) : placeRank w a < total w :=
  Nat.lt_of_lt_of_le (inside ok).2 (monotone w ok.1)

theorem disjoint (one : Inside w g n) (two : Inside w q n) : g = q := by
  rcases Nat.lt_trichotomy g q with less|eq|less
  · exact (Nat.not_lt_of_ge (Nat.le_trans (monotone w less) two.1) one.2).elim
  · exact eq
  · exact (Nat.not_lt_of_ge (Nat.le_trans (monotone w less) one.1) two.2).elim

theorem separated {b : Place} (one : a.Valid w) (two : b.Valid w)
    (same : placeRank w a = placeRank w b) : a = b := by
  have eq := disjoint (inside one) (same.symm ▸ inside two : Inside w b.group (placeRank w a))
  cases a;cases b
  cases eq
  rw [placeRank,placeRank] at same
  exact congrArg _ ((Fields.separates one.2 two.2).mp (Nat.add_left_cancel same))

set_option maxRecDepth 4096 in
theorem capacity : groups 128 = 37 ∧ total 128 = 1096896573456 ∧
    2^39 < total 128 ∧ total 128 ≤ 2^40 ∧ 2^40-total 128 = 2615054320 := by
  decide +kernel

theorem word_bound (ok : a.Valid 128) : placeRank 128 a < 2^40 :=
  Nat.lt_of_lt_of_le (bounded ok) capacity.2.2.2.1

end RCompress.Zstd.Joined.Stored.Compact.Layout
