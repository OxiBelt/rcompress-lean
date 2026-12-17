import RCompress.Formats.Brotli.Snapshots.MaskUnrank

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

def encodePair (t : Table) (n : Nat) (q : State) (p : Pair) :=
  if accepts n q p then some (rank t q (witness n q p)) else none

variable {t : Table} {q : State} {n i : Nat} {p : Pair}

theorem uniqueRank (ok : Sound t n) (valid : Valid q) {j : Nat}
    (a : unrank t n q i = some p) (b : unrank t n q j = some p) : i = j := by
  rw [unrankEq ok valid] at a b
  have lt := (List.getElem?_eq_some_iff.mp a).choose
  exact (List.Nodup.getElem?_inj lt (distinct ..)).mp (a.trans b.symm)

theorem back (ok : Sound t n) (valid : Valid q) (possible : Possible n q p) :
    unrank t n q (rank t q (witness n q p)) = some p := by
  have h : Sound t (witness n q p).length := by rwa [witness_length]
  have v := roundtrip h valid
  rwa [witness_length,(witness_iff ..).mp possible] at v

theorem inverse (ok : Sound t n) (valid : Valid q) :
    encodePair t n q p = some i ↔ unrank t n q i = some p := by
  constructor
  · rw [encodePair]
    split
    next h => intro e;cases e;exact back ok valid ((accepts_iff ..).mp h)
    next => intro h;contradiction
  · intro got
    have h := correct ok valid got
    rw [encodePair,ite_eq_left ((accepts_iff ..).mpr h)]
    exact congrArg some (uniqueRank ok valid (back ok valid h) got)

theorem canonical {xs : Bytes} (ok : Sound t xs.length) (valid : Valid q) :
    encodePair t xs.length q (observe q xs) = some (rank t q xs) :=
  (inverse ok valid).mpr (roundtrip ok valid)

theorem domain (ok : Sound t n) (valid : Valid q) (i : Nat) :
    (∃ p, encodePair t n q p = some i) ↔ i < mass n q := by
  simp only [inverse ok valid]
  have miss := outside ok valid i
  cases h : unrank t n q i with
  | none => rw [h] at miss;simp [Nat.not_lt.mpr (miss.mp rfl)]
  | some p =>
    have hlt : i < mass n q := Nat.lt_of_not_ge fun bad => by
      have e := miss.mpr bad
      rw [h] at e;contradiction
    simp [hlt]

end Ordinal

end RCompress.Brotli.Snapshots
