import RCompress.Core.Grammar

namespace RCompress.Wire.Grammar
variable {α : Type} {g : Grammar α} {k : Nat} {xs : Bits} {x : α}

def Bounded (g : Grammar α) (k : Nat) := ∀ x bs, g.accepts x bs → bs.length ≤ k

def Extendible (g : Grammar α) (bs : Bits) :=
  g.run bs = none ∧ ∃ more a r, g.run (bs++more) = some (a,r)

theorem incomplete (miss : g.run xs = none) {a r extra}
    (form : g.accepts x a)
    (same : xs++extra = a++r) : xs.length < a.length := by
  apply Nat.lt_of_not_ge
  intro shorter
  have prefixEq : xs.take a.length = a := by
    have h := congrArg (List.take a.length) same
    rwa [List.take_append_of_le_length shorter,List.take_left] at h
  have eq := List.take_append_drop a.length xs
  rw [prefixEq] at eq
  have present := g.run_append form (xs.drop a.length)
  rw [eq,miss] at present;contradiction

theorem Extendible.lt (ok : g.Extendible xs) (bound : g.Bounded k) : xs.length < k := by
  obtain ⟨miss,_,a,_,step⟩ := ok
  obtain ⟨w,accepted,eq⟩ := (run_iff ..).mp step
  exact Nat.lt_of_lt_of_le (incomplete miss accepted eq) (bound _ _ accepted)

theorem permanent (bound : g.Bounded k) (miss : g.run xs = none) (full : k ≤ xs.length)
    (more : Bits) : g.run (xs++more) = none := by
  cases found : g.run (xs++more) with
  | none => rfl
  | some pair =>
    obtain ⟨a,r⟩ := pair
    exact False.elim ((Nat.not_lt_of_ge full) (Extendible.lt ⟨miss,more,a,r,found⟩ bound))

theorem delayed (ok : g.accepts x xs) (n : Nat) (short : n < xs.length) :
    g.Extendible (xs.take n) := by
  constructor
  · cases found : g.run (xs.take n) with
    | none => rfl
    | some pair =>
      obtain ⟨a,r⟩ := pair
      obtain ⟨_,active,h⟩ := (run_iff ..).mp found
      have e := List.take_append_drop n xs
      rw [h,List.append_assoc] at e
      have stuck := (g.unique active ok (e.trans (List.append_nil _).symm)).2
      have len := congrArg List.length stuck
      rw [List.length_append,List.length_drop,List.length_nil] at len;omega
  · exact ⟨xs.drop n,x,[],by rw [List.take_append_drop];simpa using g.run_append ok []⟩

theorem optimal (bound : g.Bounded k) (worst : ∃ x bs, g.accepts x bs ∧ bs.length = k)
    (n : Nat) : (∀ bs, g.Extendible bs → bs.length < n) ↔ k ≤ n := by
  constructor
  · intro fits
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨a,bs,ok,rfl⟩ := worst
    have h := fits _ (delayed ok n small)
    rw [List.length_take] at h;omega
  · intro enough bs ok;exact Nat.lt_of_lt_of_le (ok.lt bound) enough

end RCompress.Wire.Grammar
