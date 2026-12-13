import RCompress.Cost.PositionLimit
import RCompress.Formats.Zstd.Decoder
import RCompress.Formats.Zstd.FSE.Layout

namespace RCompress.Zstd.Seq
open Wire FSE

def span := symbolBudget (131072-4)
theorem span_value : span = 1572797 := by decide +kernel

def Inside (n : Nat) (t : Table) := ∀ i x, Carries t i x → x < n

def FitsOffset (n : Nat) (ts : Option Tables) := ∀ v, ts = some v → Inside n v.off

variable {ps : Distribution} {log s i k : Nat} {t : Table} {bs : Bytes}

theorem inData (large : 4 ≤ log) (ok : FSE.Fits (2^log) ps)
    (got : Carries (build log ps) i s) : s < ps.length := by
  obtain ⟨band,hit⟩ := got
  have bound := Array.getElem?_eq_some_iff.mp hit
  have le := bound.choose
  rw [build_size] at le
  have index : i < (symbols log ps).toList.length := by simpa [symbols,scatter_size] using le
  have found := List.getElem?_eq_getElem index
  rw [built_at large ok found] at hit
  cases hit
  have positive := List.count_pos_iff.mpr (List.mem_of_getElem? found)
  rw [symbols_count large ok] at positive
  apply Nat.lt_of_not_ge
  intro largeIndex
  rw [massAt,List.getElem?_eq_none largeIndex] at positive
  contradiction

theorem builtInside {d : Description} (ok : DescriptionSpec 8 k d bs)
    (short : bs.length ≤ 131068) (wide : span ≤ s) :
    Inside s (build d.log d.weights) := by
  obtain ⟨pos,_,_,_,_,mass⟩ := ok.valid
  intro i n got
  have := inData (by omega) mass got
  have bound := ok.bound
  unfold span symbolBudget at wide
  unfold symbolBudget at bound;omega

theorem defaultsFit : Inside span ofTable := by
  intro i x got
  obtain ⟨_,hit⟩ := got
  have up : ofExpected.toList.all (fun c => c.symbol < 29) = true := by decide +kernel
  rw [of_appendix] at hit
  have le := of_decide_eq_true (List.all_eq_true.mp up _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit)))
  change x < 29 at le
  rw [span_value];omega

theorem offsetTable {prior : Option Table} {mode : Nat}
    (ok : ColumnSpec ofc prior mode t bs) (short : bs.length ≤ 131068) (wide : span ≤ s)
    (old : ∀ v, prior = some v → Inside s v) : Inside s t := by
  cases ok with
  | predefined => exact fun i x got => Nat.lt_of_lt_of_le (defaultsFit i x got) wide
  | keep same => exact old _ same
  | normalized _ spec => exact builtInside spec short wide
  | @rle x raw small _ =>
    change x < 256 at small
    intro i n got
    obtain ⟨_,hit⟩ := got
    cases i
    · cases hit;rw [span_value] at wide;omega
    · simp [Table.rle] at hit

end RCompress.Zstd.Seq
