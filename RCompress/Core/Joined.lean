import RCompress.Spec.LZ

namespace RCompress
variable {α : Type}

inductive Joined (spec : α → Bytes → Prop) : List α → Bytes → Prop where
  | nil : Joined spec [] []
  | cons {x xs a b} : spec x a → Joined spec xs b → Joined spec (x :: xs) (a ++ b)

def concatenate (decode : Nat → α → Option Bytes) (limit : Nat) : List α → Option Bytes
  | [] => some []
  | x :: xs => do
    let a ← decode limit x
    let b ← concatenate decode (limit - a.length) xs
    return a ++ b

def Bounded (decode : Nat → α → Option Bytes) (spec : α → Bytes → Prop) :=
  ∀ k x a, decode k x = some a ↔ spec x a ∧ a.length ≤ k

theorem concatenate_exact {decode : Nat → α → Option Bytes} {spec : α → Bytes → Prop}
    (valid : Bounded decode spec) : Bounded (concatenate decode) (Joined spec) := by
  intro k xs out
  constructor
  · intro got
    induction xs generalizing k out with
    | nil => cases got; exact ⟨.nil,Nat.zero_le _⟩
    | cons x xs ih =>
      obtain ⟨a,hx,run⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨b,hy,eq⟩ := Option.bind_eq_some_iff.mp run
      cases eq
      obtain ⟨sa,la⟩ := (valid ..).mp hx
      obtain ⟨sb,lb⟩ := ih _ _ hy
      exact ⟨.cons sa sb, by rw [List.length_append]; omega⟩
  · rintro ⟨run,lim⟩
    induction run generalizing k with
    | nil => rfl
    | @cons x xs a b head _ ih =>
      rw [List.length_append] at lim
      have first := (valid k x a).mpr ⟨head,by omega⟩
      have tail := ih (k := k - a.length) (by omega)
      simp [concatenate, first, tail]

end RCompress
