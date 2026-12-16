import RCompress.Formats.Zstd.Huffman.Pairs.LaneDecoder

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

/-- Start clocks at the first byte of the stream region, including
    the jump table when present. The book is already available. -/
def oneReady (n : Nat) := size n
def laneReady (n : Nat) := 6+width n
def concurrent (n : Nat) := (size n+3)/4
def physical (n : Nat) := width n

theorem critical (n : Nat) :
    (6+width n ≤ fourSize n) ∧ size (lastCount n) ≤ width n ∧
    (laneReady n < oneReady n ↔ 18 ≤ n) ∧
    (oneReady n = laneReady n ↔ n = 16 ∨ n = 17) := by
  unfold laneReady oneReady fourSize width lastCount size chunk
  omega

theorem issue (n : Nat) :
    concurrent n ≤ physical n ∧ physical n ≤ concurrent n + 1 ∧
    (physical n = concurrent n + 1 ↔ 5 ≤ n%8) := by
  unfold concurrent physical width size chunk
  omega

theorem lower {n ticks : Nat} (cap : size n ≤ 4*ticks) : concurrent n ≤ ticks := by
  unfold concurrent
  omega

theorem tight (n : Nat) : size n ≤ 4*concurrent n ∧ 4*concurrent n < size n+4 := by
  unfold concurrent
  omega

theorem cross {n : Nat} (min : 6 ≤ n) :
    size n < fourSize n ∧ concurrent n ≤ physical n ∧
    (18 ≤ n → laneReady n < oneReady n) := by
  have := span min
  exact ⟨by omega,(issue n).1,(critical n).2.2.1.mpr⟩

end RCompress.Zstd.Huffman.Pairs
