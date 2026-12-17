import RCompress.Formats.Zlib.Preset.ShortStreams

namespace RCompress.Zlib.Preset
open Wire LZ

def Witness (rule : Deflate.Dynamic.Rule) (w k : Nat)
    (h g raw : Bytes) :=
  ∃ out, out.length ≤ k ∧
    ((Deflate.Stream rule w h out raw ∧ ¬ Deflate.Stream rule w g out raw) ∨
     (Deflate.Stream rule w g out raw ∧ ¬ Deflate.Stream rule w h out raw))

variable {w b k i : Nat} {h g : Bytes} {rule : Deflate.Dynamic.Rule}

theorem range {w b k i : Nat} (live : i < need w b k) :
    3 ≤ k ∧ i < w ∧ i < 32768 ∧ (probe i).length ≤ b := by
  have hi := bounded b
  unfold need reach at live
  split at live
  next => omega
  next =>
    have inner : i < radius b := by omega
    exact ⟨by omega,by omega,by omega,(fits (Nat.lt_of_lt_of_le inner hi) b).mpr inner⟩

theorem oneWay (rule : Deflate.Dynamic.Rule) (limit : w ≤ 32768)
    (live : i < need w b k) {x : UInt8} (hit : slot h i = some x) (bad : slot g i ≠ some x) :
    let y := periodic h (i+1) 3
    y.length ≤ k ∧ Deflate.Stream rule w h y (probe i) ∧
    ¬Deflate.Stream rule w g y (probe i) := by
  obtain ⟨credit,small,cap,_⟩ := range live
  have valid : i < h.length := by
    by_cases lt : i < h.length
    · exact lt
    rw [slot,List.getElem?_eq_none (by rw [List.length_reverse];omega)] at hit
    contradiction
  have raw := (parsed.mp (present rule valid small limit)).2
  refine ⟨by simpa,raw,fun other => ?_⟩
  have a := (firstByte cap raw).2.2
  have z := (firstByte cap other).2.2
  exact bad (z.symm.trans (a.trans hit))

theorem separates (rule : Deflate.Dynamic.Rule) (limit : w ≤ 32768)
    (live : i < need w b k) (diff : slot h i ≠ slot g i) :
    (probe i).length ≤ b ∧ Witness rule w k h g (probe i) := by
  refine ⟨(range live).2.2.2,?_⟩
  cases a : slot h i with
  | some x =>
    have b := oneWay rule limit live a (show slot g i ≠ some x by rw [←a];exact Ne.symm diff)
    exact ⟨_,b.1,.inl b.2⟩
  | none =>
    cases z : slot g i with
    | none => exact (diff (a.trans z.symm)).elim
    | some x =>
      have b := oneWay rule limit live z (show slot h i ≠ some x by rw [←z];exact diff)
      exact ⟨_,b.1,.inr b.2⟩

end RCompress.Zlib.Preset
