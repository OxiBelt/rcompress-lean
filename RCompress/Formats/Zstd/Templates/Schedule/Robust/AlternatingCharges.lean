import RCompress.Formats.Zstd.Templates.Schedule.Robust.AmortizedExpansion

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

namespace Cycle

def buyHigh := [costly]
def moveLow := [List.replicate 20 (0 : UInt8) ++ [15],List.replicate 35 188 ++ [203]]
def renew := [List.replicate 29 (240 : UInt8) ++ [255]]
def pad : List Bytes := [[]]

theorem jobs_exact :
    jobs buyHigh = [⟨29,21,[240]⟩] ∧ jobs moveLow = [⟨24,18,[0]⟩,⟨39,26,[188]⟩] ∧
    jobs renew = [⟨33,23,[240]⟩] := by decide +kernel

theorem prices :
    baseline (jobs buyHigh) = 29 ∧ baseline (jobs moveLow) = 63 ∧
    baseline (jobs renew) = 33 ∧ baseline (jobs pad) = 3 := by
  rw [jobs_exact.1,jobs_exact.2.1,jobs_exact.2.2]
  simp [baseline,pad,jobs,job,selectBlock,Block.length]

theorem firstStep :
    (send none buyHigh 6 false).cost = 35 ∧
    (send none buyHigh 6 false).state = some 240 := by
  simp only [send,jobs_exact.1]
  decide +kernel

theorem secondStep :
    (send (some 240) moveLow 6 false).cost = 62 ∧
    (send (some 240) moveLow 6 false).state = some 0 := by
  simp only [send,jobs_exact.2.1]
  decide +kernel

theorem thirdStep :
    (send (some 0) renew 6 false).cost = 37 ∧
    (send (some 0) renew 6 false).state = some 240 := by
  simp only [send,jobs_exact.2.2]
  decide +kernel

theorem lastStep (flag : Bool) :
    (send (some 240) pad 6 flag).cost = 3 ∧
    (send (some 240) pad 6 flag).state = some 240 := by
  cases flag <;> decide +kernel

end Cycle

end Robust

end RCompress.Zstd.Templates.Schedule
