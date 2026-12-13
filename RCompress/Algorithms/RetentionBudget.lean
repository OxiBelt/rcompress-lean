import RCompress.Cost.RetentionWork

namespace RCompress.Retention.Cut
variable {S V : Type}

/-- An absent ceiling means unbounded. Accept equality, as a hold wins
    ties against replacement and the first menu entry wins menu ties. -/
abbrev Ceiling := Option Nat

def allowed (c : Ceiling) (n : Nat) := c.all (n ≤ ·)

def trim (c : Ceiling) (q : Quote S V) :=
  if allowed c q.cost then some q else none

def rest (c : Ceiling) (n : Nat) := c.map (· - n)

def cap (c : Ceiling) (alternative : Option (Quote S V)) : Ceiling :=
  match alternative with
  | none => c
  | some q => some (min q.cost (c.getD q.cost))

theorem allowed_iff (c : Ceiling) (n : Nat) :
    allowed c n = true ↔ ∀ m, c = some m → n ≤ m := by
  cases c <;> simp [allowed]

theorem smaller {c : Ceiling} {a b : Nat} (le : a ≤ b) (ok : allowed c b) : allowed c a :=
  (allowed_iff ..).mpr fun _ eq => Nat.le_trans le ((allowed_iff ..).mp ok _ eq)

theorem tail {c : Ceiling} {a b : Nat} (fits : allowed c a) :
    allowed (rest c a) b = true ↔ allowed c (a+b) = true := by
  cases c with
  | none => simp [allowed,rest]
  | some n => simp [allowed,rest] at *;omega

theorem takeHold (c : Ceiling) (q : Quote S V) (alt : Option (Quote S V)) :
    trim c (pick alt q) =
      if allowed (cap c alt) q.cost then some q else alt.bind (trim c) := by
  cases alt with
  | none => rfl
  | some a =>
    cases c with
    | none =>
      simp [trim,pick,cap,allowed]
      split <;> split <;> first | rfl | omega
    | some n =>
      by_cases cheaper : a.cost < q.cost
      · simp [trim,pick,cap,allowed,cheaper,Nat.le_min,Nat.not_le_of_gt cheaper]
      · have le := Nat.le_of_not_gt cheaper
        by_cases fits : q.cost ≤ n
        · simp [trim,pick,cap,allowed,cheaper,Nat.le_min,le,fits]
        · have big : ¬a.cost ≤ n := by omega
          simp [trim,pick,cap,allowed,cheaper,Nat.le_min,big,fits]

end RCompress.Retention.Cut
