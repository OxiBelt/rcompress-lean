import RCompress.Formats.Brotli.Scalars.SignatureIndex

namespace RCompress.Brotli.Scalars

/-- Test just one predicted wire parameter in the original decoder,
    bypassing both normalized byte strings. -/
def guess (every : Bool) (xs ys : Bytes) : Parameter :=
  ⟨difference every xs ys%65536,Nat.mod_lt _ (by decide)⟩

def replay (every : Bool) (xs ys : Bytes) : Option Span :=
  let m := period every xs
  let d := difference every xs ys
  if wire every (guess every xs ys) xs = ys then some (interval m d) else none

theorem testOne (every : Bool) (xs ys : Bytes) :
    wire every (guess every xs ys) xs = ys ↔
    normal every xs = normal every ys ∧ Allowed (period every xs) (difference every xs ys) := by
  have d := less every xs ys
  have ok : Supported (period every xs) := options _
  rw [wire,wireMatch,parameter ok d]
  have mod : (guess every xs ys).val % stride (period every xs) =
      difference every xs ys%65536 := Nat.mod_eq_of_lt (start_lt d)
  rw [mod,and_iff_left rfl]

theorem once (every : Bool) (xs ys : Bytes) : replay every xs ys = inferShift every xs ys := by
  simp only [replay,inferShift,testOne]

theorem some_iff (every : Bool) (xs ys : Bytes) :
    wire every (guess every xs ys) xs = ys ↔ ∃ p, wire every p xs = ys := by
  constructor
  · exact fun h => ⟨_,h⟩
  · intro hit
    apply Classical.byContradiction
    intro no
    have miss : inferShift every xs ys = none := by
      rw [← once,replay,ite_eq_right no]
    exact (failure ..).mp miss hit

end RCompress.Brotli.Scalars
