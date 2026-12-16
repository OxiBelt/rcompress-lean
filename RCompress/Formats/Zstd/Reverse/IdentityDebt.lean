import RCompress.Formats.Zstd.Reverse.FieldPotential

namespace RCompress.Zstd.Backward.Cost
open LZ

def equalBound (a b : Option Nat) := a.isSome && (a == b)
def adjacent (q : Cube) := equalBound q.first q.second || equalBound q.second q.third

def extra (q : Cube) (k : Link) :=
  if k = .same ∧ 0 < slots q ∧ adjacent q = false then 1 else 0

variable {q : Cube} {d v n : Nat} {x : Packed}

theorem forced {p : Need} (born : pull 1 d v p = some q)
    (short : v ≤ 3) (same : normalize q (link v) = .same) :
    adjacent q = true := by
  obtain ⟨m,tag,ok⟩ := Option.bind_eq_some_iff.mp born
  obtain ⟨t,_,hit⟩ := Option.bind_eq_some_iff.mp ok
  change m.pull d t = some q at hit
  unfold Move.pull at hit
  split at hit
  next =>
    have choices : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases choices with rfl|rfl|rfl|rfl
    · simp [select] at tag
    · simp [select] at tag;subst m;cases hit
      simp [normalize,link,derive] at same
      simp [adjacent,equalBound]
      grind
    · simp [select] at tag;subst m;cases hit
      simp [normalize,link,derive] at same
      simp [adjacent,equalBound]
      grind
    · simp [select] at tag;subst m;cases hit
      have impossible := Alphabet.stable
        (q := ⟨t.second,t.third,some d⟩) (k := .minus) rfl
      exact (nomatch impossible.symm.trans same)
  contradiction

theorem redundant (born : advance (.copy d n) v x = some (q,.same))
    (short : v ≤ 3) : adjacent q := by
  rw [advance,earlier,annotate] at born
  cases seen : pull 1 d v (expand x).fresh with
  | none => rw [seen] at born;contradiction
  | some y =>
    rw [seen,Option.map_some,pack] at born
    obtain ⟨rfl,h⟩ := Prod.mk.inj (Option.some.inj born)
    exact forced seen short h

theorem flat {t : Token} {k : Link} (born : advance t v x = some (q,k))
    (spend : 0 < extra q k) : slots q ≤ load x := by
  unfold extra at spend
  split at spend
  next yes =>
    obtain ⟨rfl,_,no⟩ := yes
    cases t with
    | lit b =>
      have le := literal b v x
      rw [born] at le
      exact le
    | copy d n =>
      have long : ¬v ≤ 3 := by
        intro short
        rw [redundant born short] at no
        contradiction
      have le := one d n v x
      rw [ite_eq_right long,Nat.add_zero,born] at le
      exact le
  contradiction

end RCompress.Zstd.Backward.Cost
