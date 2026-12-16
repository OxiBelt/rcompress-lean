import RCompress.Formats.Zstd.Joint.ExactClasses

namespace RCompress.Zstd.Joined.Stored.Kind

/-- Reset to a canonical representative before every transition. -/
def advance (k : Kind) (a : Option Nat) (d room : Nat) :=
  (k.code room (k.witness a+d), k.curve d a)

variable {h d room : Nat}

theorem consistent (k : Kind) (n : Nat) (within : d + room ≤ h) :
    let hit := k.advance (k.code h n) d room
    hit.1 = k.code room (n+d) ∧ k.meter.pay n + hit.2 = k.meter.pay (n+d) := by
  have eq := (k.classify h _ _).mpr (k.recover (k.contains h n))
  have le := k.meter.ordered (Nat.le_add_right n d)
  refine ⟨(k.classify ..).mp (k.meter.shift eq within),?_⟩
  simp only [advance,← k.reconstruct n (show d ≤ h by omega)]
  omega

/-- In this diagnostic the counter may advance by more than one
    and the horizon can shrink by more than the increment. -/
def process (k : Kind) (initial : Option Nat) (paid : Nat) :
    List (Nat × Nat) → Option Nat × Nat
  | [] => (initial,paid)
  | (d,h)::ds =>
    let r := k.advance initial d h
    process k r.1 (paid+r.2) ds

inductive Fits : Nat → List (Nat × Nat) → Nat → Nat → Prop
  | done (h : Nat) : Fits h [] h 0
  | more {h j w d m : Nat} {ds : List (Nat × Nat)} :
    d+j ≤ h → Fits j ds w m → Fits h ((d,j)::ds) w (d+m)

theorem telescope (k : Kind) (n : Nat) {ds : List (Nat × Nat)} {m : Nat}
    (path : Fits h ds room m) :
    process k (k.code h n) (k.meter.pay n) ds =
      (k.code room (n+m),k.meter.pay (n+m)) := by
  induction path generalizing n with
  | done => rfl
  | @more h j w d m ds small _ ih =>
    have ⟨same,eq⟩ := k.consistent n small
    rw [process]
    rw [same,eq,ih,Nat.add_assoc]

end RCompress.Zstd.Joined.Stored.Kind
