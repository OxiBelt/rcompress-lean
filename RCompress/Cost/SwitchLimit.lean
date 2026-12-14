import RCompress.Formats.Brotli.SwitchInvariant
import RCompress.Experiments.PeakCategory
import RCompress.Cost.CategoryRequest

namespace RCompress.Brotli.SwitchRule
open Wire Limit

variable {s : Category} {sw : Switches} {t : Nat} {xs rest : Bits}

theorem early_reject (ready : s.codes = some sw) (boundary : s.remaining = 0)
    (wrong : sw.types.symbol.run xs = some (s.current+2,rest)) :
    (early s).run xs = none := by
  simp only [early,ready,boundary,ne_eq,not_true_eq_false,↓reduceIte,Grammar.run_bind,wrong,
    Option.bind_some,Grammar.run_reject]

theorem cannot_finish (ok : Proper s) (ready : s.codes = some sw)
    (boundary : s.remaining = 0) (active : sw.types.Active (s.current+2)) (tail : Bits) :
    s.request.run (sw.types.word (s.current+2) ++ tail) = none := by
  rw [← early_eq ok]
  exact early_reject ready boundary (Code.consume active _)

/-- Maximum length of a count that a late check would have to
    finish when that count is decodable. Not a cycle estimate. -/
theorem avoided (valid : BoundedCat s) (ready : s.codes = some sw)
    (got : (blockCount sw.counts).run xs = some (t,rest)) :
    xs.length ≤ 39+rest.length := count (valid.2.2 sw ready).2 got

theorem reachable_width :
    (blockCount Peak.countCode).run Peak.startCount = some (16625,[]) ∧
      Peak.startCount.length = 39 := by
  have found := Peak.countRead []
  rw [List.append_nil] at found
  have len : (Peak.countCode.word 25).length = 15 :=
    (Peak.word_length Peak.completeCounts 25).trans rfl
  exact ⟨found,by rw [Peak.startCount,List.length_append,len,low_length]⟩

end RCompress.Brotli.SwitchRule
