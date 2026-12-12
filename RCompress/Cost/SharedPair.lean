import RCompress.Formats.Shared.Fused

namespace RCompress.Shared.Fused
open Wire Brotli Uniform Shared.One Split

variable {d r : Nat} {m : Mode}

def cost (m : Mode) (d r : Nat) :=
  let extraCmd := if sameTag d r then 0 else 12
  match m with
  | .explicitTag => extraCmd + p.bits (tag d)
  | .cacheTag => extraCmd + 8
  | .implicitTag => 12

def fixed (d r : Nat) :=
  (win d).wire.length + 69 + 4*extra (d+r) + (tailOf (q d)).length +
    (tailOf (q r)).length + p.bits (tag d)

theorem indicator {a : Command} (ok : a.Valid) :
    decide (tagOf a < 128) = a.implicitDistance := by
  have h := (command_roundtrip ok []).2
  simp only [commandLengths,Grammar.run_bind] at h
  obtain ⟨⟨_,_⟩,_,tail⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,pair⟩ := Option.bind_eq_some_iff.mp tail
  exact congrArg Command.implicitDistance (Prod.mk.inj (Option.some.inj pair)).1

theorem different (a : (q d).Valid) (b : (Mode.implicitTag.lastCmd r).Valid) :
    tagOf (q d) ≠ tagOf (Mode.implicitTag.lastCmd r) := by
  have e := indicator a
  intro eq
  rw [eq,indicator b] at e
  contradiction

theorem exact_size (x : 2 ≤ d) (y : 2 ≤ r) (hi : d+r ≤ 16777216)
    (ok : m.enabled r) : (raw m d r).length = fixed d r + cost m d r := by
  have nLen : (finalHeader (d+r)).length = 20 + 4*extra (d+r) := by
    simp [finalHeader];omega
  have length := Duo.wire_size 0 (tagOf (q d)) (tagOf (m.lastCmd r))
    (tag d) (m.second d) (tailOf (q d)) (tailOf (m.lastCmd r)) (payload d) (m.lastTail d)
  change (head m d r ++ body m d r).length = _ at length
  have last : (tailOf (m.lastCmd r)).length = (tailOf (q r)).length := rfl
  rw [raw,List.length_append,List.length_append,nLen,length,last]
  have large : tag d ≠ 0 := by
    have h : 16 ≤ tag d := (p.inverse_extra {} (show 0 < d by omega)).1
    omega
  have len : (payload d).length = p.bits (tag d) := low_length ..
  cases m with
  | explicitTag =>
    simp only [Mode.second,Mode.lastTail,reduceCtorEq,↓reduceIte,len,
      show Mode.explicitTag.lastCmd r = q r from rfl,fixed,cost,sameTag]
    omega
  | cacheTag =>
    simp only [Mode.second,Mode.lastTail,reduceCtorEq,↓reduceIte,large,len,List.length_nil,
      show Mode.cacheTag.lastCmd r = q r from rfl,fixed,cost,sameTag]
    omega
  | implicitTag =>
    have ne := different (valid x (by omega)) (Mode.legal ok y (by omega))
    simp only [Mode.second,Mode.lastTail,reduceCtorEq,↓reduceIte,ne,len,List.length_nil,fixed,cost]
    omega

/-- On a tag change, implicit reuse removes the second distance
    completely. Otherwise charge the eight-bit cost of a binary book
    only when it saves strictly more than eight tail bits. -/
def pick (d r : Nat) :=
  if Mode.implicitTag.enabled r ∧ ¬sameTag d r then Mode.implicitTag
  else if 8 < p.bits (tag d) then Mode.cacheTag else Mode.explicitTag

theorem legal (d r : Nat) : (pick d r).enabled r := by
  unfold pick
  split
  next both => exact both.1
  next => split <;> exact .inl (by decide)

theorem minimum (ok : m.enabled r) (d : Nat) :
    cost (pick d r) d r ≤ cost m d r := by
  rw [pick]
  split
  next best =>
    cases m <;> simp [cost,best.2]
  next gated =>
    cases m with
    | explicitTag | cacheTag => split <;> simp only [cost] <;> omega
    | implicitTag =>
      have same : sameTag d r := by
        by_cases h : sameTag d r
        · exact h
        · exact False.elim (gated ⟨ok,h⟩)
      split <;> simp only [cost,same,↓reduceIte] <;> omega

theorem bit_optimal (x : 2 ≤ d) (y : 2 ≤ r) (hi : d+r ≤ 16777216)
    (ok : m.enabled r) :
    (raw (pick d r) d r).length ≤ (raw m d r).length := by
  rw [exact_size x y hi (legal d r),exact_size x y hi ok]
  exact Nat.add_le_add_left (minimum ok d) _

theorem byte_optimal (x : 2 ≤ d) (y : 2 ≤ r) (hi : d+r ≤ 16777216)
    (ok : m.enabled r) :
    (emit (pick d r) d r).length ≤ (emit m d r).length := by
  rw [emit,emit,pack_length,pack_length]
  have := bit_optimal x y hi ok
  omega

end RCompress.Shared.Fused
