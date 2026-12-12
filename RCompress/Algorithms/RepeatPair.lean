import RCompress.Formats.Zstd.Assignments

/-!
An offset rewrite for zero-literal pairs. A shifted repeat of slot 2
can tie a predecessor insertion on distance. The latter leaves an extra
copy of the distance in slot 3, allowing the next repeat to use it.
-/
namespace RCompress.Zstd

def pair (d : Nat) : List Request := [⟨0,d⟩,⟨0,d⟩]

def beforePair (d a : Nat) : Repeats := ⟨d+1,d,a⟩
def afterPair (d : Nat) : Repeats := ⟨d,d,d+1⟩

variable {d a : Nat} {r s t : Repeats} {qs : List Request} {vs : List Nat}

theorem Realizes.append {qs' : List Request} {vs' : List Nat}
    (one : Realizes r qs vs s) (two : Realizes s qs' vs' t) :
    Realizes r (qs ++ qs') (vs ++ vs') t := by
  induction one with
  | nil => exact two
  | cons move dist _ ih => exact .cons move dist (ih two)

theorem Realizes.length (run : Realizes r qs vs s) : vs.length = qs.length := by
  induction run <;> simp [*]

theorem explicit (r : Repeats) (l : Nat) (pos : 0 < d) :
    Transition r l (d+3) ⟨d,r.first,r.second⟩ := (alias_iff.mp (raw_alias r l pos)).1

theorem setup_pair (r : Repeats) (pos : 0 < d) :
    Realizes r [⟨0,d⟩,⟨0,d+1⟩] [d+3,d+4] (beforePair d r.first) :=
  .cons (explicit r _ pos) rfl
    (.cons (explicit _ _ (show 0 < d+1 by omega)) rfl (.nil _))

theorem local_pair (a : Nat) (pos : 0 < d) :
    Realizes (beforePair d a) (pair d) [1,d+3] (afterPair d) :=
  .cons (.inr (.inr (.inl ⟨.inr ⟨rfl,rfl⟩, rfl⟩))) rfl
    (.cons (explicit _ _ pos) rfl (.nil _))

theorem delayed_pair (a : Nat) (pos : 0 < d) :
    Realizes (beforePair d a) (pair d) [3,2] (afterPair d) :=
  .cons (.inr (.inr (.inr (.inr ⟨rfl, rfl, by simp [beforePair, pos], rfl⟩)))) rfl
    (.cons (.inr (.inr (.inr (.inl ⟨.inr ⟨rfl,rfl⟩, rfl⟩)))) rfl (.nil _))

theorem pair_saving (hd : 5 ≤ d) (s : Repeats) :
    extraPrice ([3,2],s) + ((d+3).log2 - 2) = extraPrice ([1,d+3],s) ∧
    extraPrice ([3,2],s) < extraPrice ([1,d+3],s) := by
  have lower : 3 ≤ (d+3).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  simp [extraPrice, show Nat.log2 3 = 1 by decide, show Nat.log2 2 = 1 by decide,
    show Nat.log2 1 = 0 by decide]
  omega

/-- Independent of the ordering of the alias enumerator. -/
theorem pair_options (hd : 5 ≤ d) (ha : a ≠ d)
    (ok : Realizes (beforePair d a) (pair d) vs t) :
    t = afterPair d ∧
    (vs = [1,d+3] ∨ vs = [3,2] ∨ vs = [3,d+3] ∨ vs = [d+3,2] ∨ vs = [d+3,d+3]) := by
  cases ok with
  | cons first one tail =>
    cases tail with
    | cons second two last =>
      cases last
      simp only [beforePair, afterPair, Transition] at *
      grind

theorem pair_optimal (hd : 5 ≤ d) (ha : a ≠ d)
    (ok : Realizes (beforePair d a) (pair d) vs t) :
    extraPrice ([3,2], afterPair d) ≤ extraPrice (vs,t) := by
  have lower : 3 ≤ (d+3).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  obtain ⟨rfl, choices⟩ := pair_options hd ha ok
  rcases choices with rfl | rfl | rfl | rfl | rfl <;>
    simp [extraPrice, show Nat.log2 3 = 1 by decide, show Nat.log2 2 = 1 by decide,
      show Nat.log2 1 = 0 by decide] <;> omega

/-- The replacement is valid at any boundary with the prescribed
    repeat state, even if the rest of the stream depends on all slots. -/
theorem pair_context (hd : 5 ≤ d)
    {pre post : List Request} {left right : List Nat}
    (start : Realizes r pre left (beforePair d a))
    (finish : Realizes (afterPair d) post right t) :
    Realizes r (pre ++ pair d ++ post) (left ++ [3,2] ++ right) t ∧
    extraPrice (left ++ [3,2] ++ right,t) < extraPrice (left ++ [1,d+3] ++ right,t) := by
  refine ⟨(start.append (delayed_pair a (by omega))).append finish, ?_⟩
  have less := (pair_saving hd t).2
  simp only [extraPrice, List.map_append, List.sum_append] at *
  omega

end RCompress.Zstd
