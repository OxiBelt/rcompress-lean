import RCompress.Formats.Zlib.Preset.SeparatorWriter

namespace RCompress.Zlib.Preset
open Wire LZ

variable {m : Header} {d e body : Bytes} {k : Nat}

theorem absent {d : Bytes} {i : Nat} (no : ¬i < d.length) : slot d i = none := by
  rw [slot,List.getElem?_eq_none (by rw [List.length_reverse];omega)]

theorem different (valid : m.Valid) (on : m.preset) (got : separate m k d e = some body) :
    Zlib.decode (some d) k (m.bytes++body) ≠ Zlib.decode (some e) k (m.bytes++body) := by
  simp only [separate] at got
  split at got
  next =>
    split at got
    next test =>
      cases got
      have gap := firstDiff (Nat.lt_of_lt_of_le test.1 (window valid))
      by_cases hit : (compare d e).equalSlots < d.length
      · rw [ite_eq_left hit]
        exact orientation valid on test.1 test.2 hit gap
      · rw [ite_eq_right hit]
        have enough : (compare d e).equalSlots < e.length := by
          apply Nat.lt_of_not_ge
          intro low
          exact gap ((absent hit).trans (absent (Nat.not_lt.mpr low)).symm)
        exact Ne.symm (orientation valid on test.1 test.2 enough (Ne.symm gap))
    next => contradiction
  next no =>
    cases got
    exact idSeparation valid on k (mt (idEq d e).mpr no)

theorem attained (m : Header) (k : Nat) (d e : Bytes) :
    (separate m k d e).map (fun y => (m.bytes ++ y).length) =
      ((compare d e).first m.window k).map (· + 10) := by
  simp only [separate,Comparison.first]
  split
  · split
    · simp [Header.bytes,bodyAt,size]
    · rfl
  · simp [Header.bytes,size,vacantLength]

theorem minimal (valid : m.Valid) (on : m.preset) (got : separate m k d e = some body)
    (y : Bytes) (diff : Zlib.decode (some d) k (m.bytes++y) ≠ Zlib.decode (some e) k (m.bytes++y)) :
    (m.bytes++body).length ≤ (m.bytes++y).length := by
  have eq := attained m k d e
  rw [got,Option.map_some] at eq
  obtain ⟨_,cost,fit⟩ := Option.map_eq_some_iff.mp eq.symm
  rw [←fit]
  exact Nat.le_of_not_gt fun less => diff (prior valid on cost y less)

theorem failure (valid : m.Valid) (on : m.preset) :
    separate m k d e = none ↔
      ∀ y : Bytes, Zlib.decode (some d) k (m.bytes++y) = Zlib.decode (some e) k (m.bytes++y) := by
  constructor
  · intro h y
    have eq := attained m k d e
    rw [h,Option.map_none] at eq
    have no := Option.map_eq_none_iff.mp eq.symm
    have ok : Compatible m y.length k d e := by
      rw [least valid on,no]
      simp
    exact ok y (by omega)
  · intro ok
    cases got : separate m k d e with
    | none => rfl
    | some a => exact (different valid on got (ok a)).elim

end RCompress.Zlib.Preset
