import RCompress.Formats.Brotli.Staged.MixMethod
import RCompress.Cost.StageCompare

namespace RCompress.Brotli.Staged.Choices
open Wire Script

def adaptive (large : Bool) (w : Nat) := (select large w).method.plan large

def read (large : Bool) (w : Nat) := Script.drive w (adaptive large w)

variable {w : Nat}

theorem model (large : Bool) (room : 24 ≤ w) :
    Models w (select large w).bill.total (adaptive large w) (coding large) :=
  (support (selected large room)).model

theorem exact (large : Bool) (room : 24 ≤ w) (parts : List Bits) :
    (read large w parts).result = (coding large).run parts.flatten :=
  (model large room).refines parts

theorem tradeoff {large : Bool} {q : Choices} (fit : q.Fits large w) (parts : List Bits) :
    let a := (read large w parts).stats
    a.successes ≤ q.bill.total ∧ a.misses ≤ max 1 parts.length ∧
      a.saved ≤ (w-1)*max 1 parts.length ∧ a.peak < w := by
  have ok := (model large fit.1).drive parts
  refine ⟨Nat.le_trans ok.counts.success (optimal fit),ok.counts.failure,ok.calls.2.1,?_⟩
  have := ok.counts.maximum
  exact Nat.lt_of_le_of_lt this (by have := fit.1;omega)

theorem savings {large : Bool} {data : Categories × Coding}
    (room : 24 ≤ w) (prior : List Bits) (last : Bits) (pos : 0 < last.length)
    (ok : (coding large).accepts data (prior.flatten++last)) :
    let a := (read large w (prior++[last])).stats.saved
    let b := (Script.drive (Limit.ceiling large) (Script.whole (coding large)) (prior++[last])).stats.saved
    a ≤ b ∧ (w ≤ prior.flatten.length → a < b) := by
  have result := (model large room).vsWhole (Limit.safe large) prior last pos ok
  exact ⟨result.1,fun lo => result.2 lo (by omega)⟩

end RCompress.Brotli.Staged.Choices
