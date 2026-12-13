import RCompress.Pipeline.OutputBundle

namespace RCompress.Brotli.Rolling.Bundle
open LZ

def send (q : Nat) (data : Bundle) (off : Nat) (out : Buffer) : Buffer :=
  if _go : off < data.size ∧ 0 < q then
    let piece := data.pull off q
    send q data (off+piece.size) (out++piece)
  else out
termination_by data.size-off
decreasing_by have := (progress _go.1 _go.2).1;omega

theorem sent (q : Nat) (positive : 0 < q) (data : Bundle) (off : Nat) (out : Buffer) :
    (send q data off out).toList = out.toList ++ data.bytes.drop off := by
  rw [send]
  split
  next go =>
    have fit := Nat.le_of_lt go.1
    rw [sent q positive,Array.toList_append,pull_eq fit,bounded fit,List.append_assoc,
      ← List.drop_drop]
    have eq : (data.bytes.drop off).drop (min q (data.size-off)) =
        (data.bytes.drop off).drop q := by
      by_cases room : q ≤ data.size-off
      · rw [Nat.min_eq_left room]
      · rw [List.drop_eq_nil_of_le (by simp [length];omega),
          List.drop_eq_nil_of_le (by simp [length];omega)]
    rw [eq,List.take_append_drop]
  next stop =>
    rw [List.drop_eq_nil_of_le (by rw [length];omega),List.append_nil]
termination_by data.size-off
decreasing_by have := (progress (by omega : off < data.size) positive).1;omega

end RCompress.Brotli.Rolling.Bundle
