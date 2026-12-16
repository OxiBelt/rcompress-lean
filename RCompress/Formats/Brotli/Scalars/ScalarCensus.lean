import RCompress.Formats.Brotli.Scalars.MatchingOracle

namespace RCompress.Brotli.Scalars

/-- Pick the least unsigned parameter without expanding the span. -/
def least (every : Bool) (xs ys : Bytes) :=
  (inferShift every xs ys).map Span.start

def aliases (every : Bool) (xs ys : Bytes) :=
  ((inferShift every xs ys).map Span.count).getD 0

theorem firstPrice (every : Bool) (xs ys : Bytes) :
    least every xs ys = (brute every xs ys).min? := by
  rw [← oracle,least]
  cases h : inferShift every xs ys with
  | none => rfl
  | some s =>
    rw [Option.map_some,expand,eq_comm,List.min?_eq_some_iff]
    refine ⟨(nonempty h).2,?_⟩
    intro b hit
    obtain ⟨i,_,rfl⟩ := List.mem_range'.mp hit
    exact Nat.le_add_right _ _

theorem cardinality (every : Bool) (xs ys : Bytes) :
    aliases every xs ys = (brute every xs ys).length := by
  rw [← oracle,aliases]
  cases inferShift every xs ys with
  | none => rfl
  | some s => exact (valuesSize s).symm

theorem census (every : Bool) (xs ys : Bytes) :
    aliases every xs ys ∈ ([0,1,32,512,65536] : List Nat) := by
  rw [aliases]
  cases hit : inferShift every xs ys with
  | none => exact List.mem_cons_self
  | some s =>
    rw [Option.map_some,Option.getD_some,(solved.mp hit).2.2]
    have opt := options (pivot every xs)
    change period every xs ∈ _ at opt
    generalize period every xs = m at *
    simp at opt
    rcases opt with rfl|rfl|rfl|rfl|rfl <;> simp [interval,stride]

end RCompress.Brotli.Scalars
