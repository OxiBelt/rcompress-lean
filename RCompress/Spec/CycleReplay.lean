import RCompress.Core.RingEnd

namespace RCompress.LZ.Rotate

variable {w d n : Nat} {h u v : Bytes} {dict : Buffer} {s : Ring}

theorem periodCongr (pos : 0 < d) (enough : d ≤ u.length)
    (same : retain d u = retain d v) (n : Nat) :
    periodic u d n = periodic v d n := by
  have len := congrArg List.length same
  simp only [retain_length] at len
  have one : Copy (retain d u) d (periodic u d n) :=
    (copy_retain (Nat.le_refl d)).mpr (periodic_spec pos enough)
  rw [same] at one
  have ok := (copy_retain (Nat.le_refl d)).mp one
  rw [ok.unique,periodic_length,periodic_eq_scalar pos (by omega : d ≤ v.length)]

theorem crop (h a : Bytes) (d : Nat) :
    retain d (a++h) = retain d (retain (d-h.length) a ++ h) := by
  by_cases short : d ≤ h.length
  · have drop (xs : Bytes) : retain d (xs++h) = retain d h := by
      rw [retain,List.length_append,
        show xs.length+h.length-d = xs.length+(h.length-d) by omega,← List.drop_drop,
        List.drop_left];rfl
    rw [drop,drop]
  · have eq : (a++h).length-d = a.length-(d-h.length) := by rw [List.length_append];omega
    have size : (retain (d-h.length) a ++ h).length ≤ d := by
      rw [List.length_append,retain_length];omega
    rw [retain,eq,List.drop_append_of_le_length (by omega : a.length-(d-h.length) ≤ a.length),
      show retain d (retain (d-h.length) a++h) = (retain (d-h.length) a++h) by rw [retain,Nat.sub_eq_zero_of_le size,List.drop_zero]]
    rfl

theorem refresh (state : s.Growing w h) (full : w ≤ h.length) (room : 0 < w)
    (pos : 0 < d) (fit : d-w ≤ dict.size) (n : Nat) :
    (finish s dict d n).Growing w (h ++ periodic (dict.toList ++ retain w h) d n) := by
  have valid : s.Holds w h := by simpa [Nat.min_eq_left full] using state.1
  have count : (retain w h).length = w := by simp [Nat.min_eq_left full]
  have done := certified valid.trim count room pos fit n
  have same := crop (retain w h) dict.toList d
  rw [count] at same
  have fitWord : d ≤ (dict.toList++retain w h).length := by
    rw [List.length_append,count,Array.length_toList];omega
  apply Ring.fromEnd done (by rw [List.length_append];omega)
  rw [result,retain_append,← periodCongr pos fitWord same]

end RCompress.LZ.Rotate
