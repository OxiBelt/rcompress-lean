import RCompress.Algorithms.RepeatFormula

namespace RCompress.Deflate.Describe.Line

variable {a : Row} {z : Pick}

theorem best (wide : 3 ≤ a.span) (low : a.need ≤ a.room) (ok : Fits a z) :
    Fits a (formula a) ∧ charge a (formula a) ≤ charge a z := by
  by_cases direct : basic a
  · rw [formula,count,ite_eq_left direct]
    exact basic_ok ok low direct
  rcases Nat.lt_or_ge (a.span*z.repeats) a.need with lt|le
  · exact under wide ok low lt direct
  · exact overfull wide ok low le direct

theorem feasible (wide : 3 ≤ a.span) (low : a.need ≤ a.room) :
    Fits a (formula a) ↔ ∃ z, Fits a z :=
  ⟨fun ok => ⟨_,ok⟩,fun ⟨_,ok⟩ => (best wide low ok).1⟩

theorem same_price (wide : 3 ≤ a.span) (low : a.need ≤ a.room) :
    (pick a).map (charge a) =
      if Fits a (formula a) then some (charge a (formula a)) else none := by
  split
  next ok =>
    obtain ⟨v,hit,le⟩ := minimum wide low ok
    rw [hit,Option.map_some,Nat.le_antisymm le (best wide low (sound hit)).2]
  next bad =>
    have none := (impossible wide low).mpr (fun found => bad ((feasible wide low).mpr found))
    rw [none];rfl

end RCompress.Deflate.Describe.Line
