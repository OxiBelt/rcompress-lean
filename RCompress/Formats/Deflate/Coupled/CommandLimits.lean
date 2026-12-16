import RCompress.Cost.CompleteFloor

namespace RCompress.Deflate.Coupled
open RCompress.Deflate.Dynamic Wire PrefixCode

variable {a : Alphabet} {prev : Option Nat} {w n : Nat} {bs : Bits} {xs : List Nat}

theorem command (h : RunSpec a prev w n bs) :
    1 ≤ n ∧ min 3 n ≤ bs.length ∧ (n ≠ 1 → 3 ≤ n) ∧
      (0 < w → n ≤ 6) := by
  cases h with
  | direct _ code =>
    obtain ⟨on,rfl⟩ := a.encoding.mp code
    have := a.progress on
    omega
  | same _ code field | small code field | large code field =>
    obtain ⟨on,rfl⟩ := a.encoding.mp code
    obtain ⟨cap,rfl⟩ := field_iff.mp field
    rw [List.length_append,low_length]
    have := a.progress on
    omega

theorem single (h : RunSpec a prev w 1 bs) :
    a.active w ∧ bs = a.word w := by
  cases h with
  | direct _ code => exact a.encoding.mp code

theorem short (h : Widths a prev xs bs) : min 3 xs.length ≤ bs.length := by
  induction h with
  | done => simp
  | step first _ ih =>
    have low := (command first).2.1
    rw [List.length_append,List.length_append,List.length_replicate]
    omega

end RCompress.Deflate.Coupled
