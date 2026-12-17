import RCompress.Formats.Container.Execute
import RCompress.Formats.Container.Layout

namespace RCompress.Container.Profiles

def under (p : Policy) (q : Profile) : Policy := {p with profile := q}

theorem transitionEq (p : Policy) (q : Profile) (s : Brotli.Standard)
    (m : Machine) (k pos : Nat) (item : Piece) :
    transition (under p q) s m k pos item = transition p s m k pos item := by
  cases item <;> rfl

theorem executeEq (p : Policy) (q : Profile) (s : Brotli.Standard)
    (m : Machine) (k : Nat) (xs : List Located) :
    execute (under p q) s m k xs = execute p s m k xs := by
  induction xs generalizing m k with
  | nil => rfl
  | cons x xs ih => simp only [execute,transitionEq,ih]

theorem runIff {p : Policy} {q : Profile} {s : Brotli.Standard}
    {m t : Machine} {k j : Nat} {xs : List Located} :
    Run (under p q) s m k xs t j ↔ Run p s m k xs t j := by
  rw [← execute_iff,← execute_iff,executeEq]

end RCompress.Container.Profiles
