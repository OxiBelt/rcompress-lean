import Init

/-!
Declarative semantics for byte-literal and backward-reference streams.
History is in chronological order and may include a preset dictionary.
The relation constrains a *completed* output, including overlap. It makes
no choice of replay order, search structure, bit price or block grammar.
-/
namespace RCompress

abbrev Bytes := List UInt8

namespace LZ

structure Limits where
  window : Nat
  minLength : Nat
  maxLength : Nat
  deriving Repr, DecidableEq

inductive Token where
  | lit (byte : UInt8)
  | copy (distance length : Nat)
  deriving Repr, DecidableEq, BEq, Inhabited

def Token.size : Token → Nat
  | .lit _ => 1
  | .copy _ n => n

/-- Every emitted byte agrees with the byte exactly d places earlier. -/
def Copy (h : Bytes) (d : Nat) (out : Bytes) : Prop :=
  0 < d ∧ d ≤ h.length ∧
  ∀ i, i < out.length → out[i]? = (h ++ out)[h.length - d + i]?

def Range (p : Limits) (d n : Nat) : Prop :=
  d ≤ p.window ∧ 0 < n ∧ p.minLength ≤ n ∧ n ≤ p.maxLength

instance (p : Limits) (d n : Nat) : Decidable (Range p d n) := by
  unfold Range
  infer_instance

def Step (p : Limits) (h : Bytes) (t : Token) (out : Bytes) : Prop :=
  match t with
  | .lit b => out = [b]
  | .copy d n => Range p d n ∧ out.length = n ∧ Copy h d out

inductive Expands (p : Limits) : Bytes → List Token → Bytes → Prop where
  | nil (h) : Expands p h [] []
  | cons {h t ts first rest} : Step p h t first → Expands p (h ++ first) ts rest →
      Expands p h (t :: ts) (first ++ rest)

variable {p : Limits} {h a b : Bytes} {t : Token} {ts : List Token}

theorem Step.size (s : Step p h t a) : a.length = t.size := by
  cases t with
  | lit x => simp [show a = [x] from s, Token.size]
  | copy _ _ => exact s.2.1

theorem Step.positive (s : Step p h t a) : 0 < a.length := by
  rw [s.size]
  cases t with
  | lit _ => exact Nat.zero_lt_succ _
  | copy _ _ => exact s.1.2.1

theorem Step.bounded (s : Step p h t a) : a.length ≤ max 1 p.maxLength := by
  rw [s.size]
  cases t with
  | lit _ => exact Nat.le_max_left _ _
  | copy _ _ => exact Nat.le_trans s.1.2.2.2 (Nat.le_max_right _ _)

@[simp] theorem expands_nil : Expands p h [] a ↔ a = [] := by
  constructor
  · intro run
    cases run
    rfl
  · rintro rfl
    exact .nil _

theorem expands_cons :
    Expands p h (t :: ts) b ↔
      ∃ first rest, Step p h t first ∧ Expands p (h ++ first) ts rest ∧ b = first ++ rest := by
  constructor
  · intro run
    cases run with
    | cons head tail => exact ⟨_, _, head, tail, rfl⟩
  · rintro ⟨_, _, head, tail, rfl⟩
    exact .cons head tail

theorem Expands.progress (run : Expands p h ts a) : ts.length ≤ a.length := by
  induction run with
  | nil => exact Nat.le_refl _
  | cons s _ ih =>
    simp only [List.length_cons, List.length_append]
    have := s.positive
    omega

theorem Expands.bound (run : Expands p h ts a) : a.length ≤ ts.length * max 1 p.maxLength := by
  induction run with
  | nil => simp
  | cons s _ ih =>
    simp only [List.length_cons, List.length_append, Nat.succ_mul]
    have := s.bounded
    omega

/-- A complete fallback encoder independent of match policy. -/
theorem literals (p : Limits) (h a : Bytes) : Expands p h (a.map Token.lit) a := by
  induction a generalizing h with
  | nil => exact .nil _
  | cons x xs ih =>
    exact .cons (first := [x]) (rest := xs) rfl (ih _)

end LZ
end RCompress
