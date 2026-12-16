import RCompress.Formats.Zstd.Reverse.AnchorFrequency

namespace RCompress.Zstd.Backward.Deferred

/-- Known earlier distances, newest first. A third distinct
    introduction settles the history before this request. -/
inductive Prior where
  | zero
  | one (a : Nat)
  | two (a b : Nat)
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Prior

def enter : Prior → Repeats → Repeats
  | .zero,r => r
  | .one a,r => Zstd.move r a
  | .two a b,r => Zstd.move (Zstd.move r b) a

def valid : Prior → Prop
  | .two a b => a ≠ b
  | _ => True

def has : Prior → Nat → Prop
  | .zero,_ => False
  | .one a,x => x = a
  | .two a b,x => x = a ∨ x = b

instance (p : Prior) : Decidable p.valid := by cases p <;> simp only [valid] <;> infer_instance
instance (p : Prior) (x : Nat) : Decidable (p.has x) := by cases p <;> simp only [has] <;> infer_instance

def level : Prior → Nat
  | .zero => 0
  | .one _ => 1
  | .two .. => 2

theorem twice (r : Repeats) (a : Nat) :
    Zstd.move (Zstd.move r a) a = Zstd.move r a := ite_eq_left (Anchor.first r a).symm

theorem again (r : Repeats) (a b : Nat) :
    Zstd.move (Zstd.move (Zstd.move r a) b) a = Zstd.move (Zstd.move r b) a := by
  cases r
  unfold Zstd.move
  grind

theorem same (p : Prior) {d : Nat} (old : p.has d) (r : Repeats) :
    p.enter (Zstd.move r d) = p.enter r := by
  cases p with
  | zero => contradiction
  | one a => exact old.symm ▸ twice r a
  | two a b =>
    rcases old with eq|eq
    · subst d;exact again r a b
    · subst d;rw [enter,enter,twice]

theorem pair (r : Repeats) {a b : Nat} (diff : a ≠ b) :
    (enter (.two a b) r).first = a ∧ (enter (.two a b) r).second = b := by
  refine ⟨Anchor.first _ _,?_⟩
  rw [enter,Zstd.move,Anchor.first,ite_eq_right diff]
  split <;> simp

theorem full (r : Repeats) {a b d : Nat} (diff : a ≠ b) (new : ¬(two a b).has d) :
    (two a b).enter (Zstd.move r d) = ⟨a,b,d⟩ := by
  have ab : b ≠ d := fun eq => new (.inr eq.symm)
  have ad : a ≠ d := fun eq => new (.inl eq.symm)
  have ⟨x,y⟩ := pair r ab
  change Zstd.move ((two b d).enter r) a = _
  rw [Zstd.move,x,y,ite_eq_right diff,ite_eq_right ad]

end Prior
end RCompress.Zstd.Backward.Deferred
