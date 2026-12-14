import RCompress.Cost.PowerGap

namespace RCompress.Brotli.Common

inductive Anchor where
  | free
  | atLevel (bits : Nat)
  | blocked
  deriving Repr, DecidableEq, BEq, Inhabited

namespace Anchor

def accepts (c : Nat) : Anchor → Bool
  | .free => true
  | .atLevel i => regular i c
  | .blocked => false

def intersect : Anchor → Anchor → Anchor
  | .free,y => y
  | x,.free => x
  | .atLevel i,.atLevel j => if i = j then .atLevel i else .blocked
  | _,_ => .blocked

variable {x y : Anchor} {c : Nat}

theorem intersection (pos : 0 < c) (x y : Anchor) :
    (x.intersect y).accepts c = true ↔ x.accepts c = true ∧ y.accepts c = true := by
  cases x <;> cases y <;> simp [intersect,accepts,decide_gap pos]
  next i j =>
    by_cases different : i ≠ j
    · simp only [ite_eq_right different,Bool.false_eq_true,false_iff]
      exact fun h => different (disjoint pos h.1 h.2)
    · have eq := Classical.byContradiction different
      subst j;simp [decide_gap pos]

theorem ext (eq : ∀ v, 0 < v → (x.accepts v = true ↔ y.accepts v = true)) : x = y := by
  have freeOnly (a : Nat) : (Anchor.atLevel a).accepts 1 = false ∨
      (Anchor.atLevel a).accepts 2 = false := by
    by_cases h : (Anchor.atLevel a).accepts 1 = true
    · have lvl : a = 0 :=
        disjoint (by decide : 0 < 1) ((decide_gap (by decide)).mp h) (first 0)
      subst a
      exact .inr (by decide +kernel)
    · exact .inl (Bool.eq_false_iff.mpr h)
  cases x <;> cases y
  all_goals first | rfl | skip
  case atLevel.atLevel i j =>
    have one := (decide_gap (Nat.two_pow_pos i)).mpr (first i)
    have two := (eq _ (Nat.two_pow_pos i)).mp one
    exact congrArg atLevel (disjoint (Nat.two_pow_pos i) (first i)
      ((decide_gap (Nat.two_pow_pos i)).mp two))
  all_goals
    have u := eq 1 (by decide)
    have v := eq 2 (by decide)
    first
    | solve | simp [accepts] at u
    | rename_i i
      have level := eq (2^i) (Nat.two_pow_pos i)
      have active : (atLevel i).accepts (2^i) = true := (decide_gap (Nat.two_pow_pos i)).mpr (first i)
      have neg := freeOnly i
      simp only [show free.accepts 1 = true by rfl, show free.accepts 2 = true by rfl,
        show blocked.accepts (2^i) = false by rfl] at u v level
      grind

theorem assoc (x y z : Anchor) : (x.intersect y).intersect z = x.intersect (y.intersect z) := by
  apply ext
  intro v pos
  simp only [intersection pos,and_assoc]

theorem comm (x y : Anchor) : x.intersect y = y.intersect x := by
  apply ext
  intro v pos
  rw [intersection pos,intersection pos,and_comm]

theorem idem (x : Anchor) : x.intersect x = x := by
  apply ext
  intro v pos
  rw [intersection pos,and_self]

end Anchor
end RCompress.Brotli.Common
