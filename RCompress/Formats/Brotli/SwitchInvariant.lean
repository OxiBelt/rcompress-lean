import RCompress.Formats.Brotli.SwitchSemantics

namespace RCompress.Brotli.SwitchRule
open Wire

def Proper (s : Category) :=
  s.current < s.size ∧
    (s.codes ≠ none → 1 < s.size ∧ s.previous < s.size ∧ s.previous ≠ s.current)

variable {s t : Category} {bs r : Bits} {sw : Switches} {tag : Nat}

theorem initial (read : category.run bs = some (s,r)) : Proper s := by
  rw [category,Grammar.run_bind] at read
  obtain ⟨⟨n,tail⟩,head,more⟩ := Option.bind_eq_some_iff.mp read
  have positive := (small_bounds head).1
  dsimp only at more
  split at more
  · cases more;simp [Proper]
  next many =>
    simp only [Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists] at more
    obtain ⟨_,_,_,_,_,_,_,_,_,done⟩ := more
    cases done
    simp [Proper];omega

theorem preserved (ok : Proper s) (hit : s.request.run bs = some (t,r)) : Proper t := by
  obtain ⟨_,step,_⟩ := exact.mp hit
  cases step with
  | only _ => exact ok
  | continueBlock _ _ => exact ok
  | switchBlock _ _ _ _ _ _ fit diff =>
    exact ⟨fit,fun active => ⟨(ok.2 active).1,ok.1,Ne.symm diff⟩⟩

theorem alias (ok : Proper s) (active : s.codes ≠ none) :
    nextType s tag = s.current ↔ tag = s.current+2 := by
  have cur := ok.1
  obtain ⟨many,_,prior⟩ := ok.2 active
  rw [nextType]
  split
  · omega
  split
  next one =>
    by_cases wraps : s.current+1 = s.size
    · rw [wraps,Nat.mod_self];omega
    · rw [Nat.mod_eq_of_lt (by omega : s.current+1 < s.size)];omega
  next => omega

/-- Cyclic and previous-type aliases always advance to a distinct
    type on reachable multi-type states. Reject the direct self code
    before decoding a possibly long count field. -/
def early (s : Category) : Grammar Category := do
  match s.codes with
  | none => pure s
  | some codes =>
    if s.remaining ≠ 0 then return {s with remaining := s.remaining-1}
    let tag ← codes.types.symbol
    if tag = s.current+2 then Grammar.reject else
      let count ← blockCount codes.counts
      let k := nextType s tag
      if k < s.size ∧ 0 < count then pure (s.change k count) else Grammar.reject

theorem early_eq (ok : Proper s) (xs : Bits) :
    (early s).run xs = s.request.run xs := by
  rw [early,Category.request]
  cases enabled : s.codes with
  | none => rfl
  | some codes =>
    dsimp only
    split
    · rfl
    simp only [Grammar.run_bind]
    cases codes.types.symbol.run xs with
    | none => rfl
    | some pair =>
      obtain ⟨code,ys⟩ := pair
      simp only [Option.bind_some]
      have agree := alias (tag := code) ok (by rw [enabled];simp)
      by_cases same : code = s.current+2
      · have dup := agree.mpr same
        simp only [same,↓reduceIte,Grammar.run_reject]
        cases (blockCount codes.counts).run ys with
        | none => rfl
        | some q =>
          obtain ⟨_,_⟩ := q
          subst code
          simp [dup]
      · have diff := mt agree.mp same
        simp [same,diff]

end RCompress.Brotli.SwitchRule
