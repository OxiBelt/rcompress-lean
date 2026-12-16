import RCompress.Formats.Zstd.Reverse.DeferredBound

namespace RCompress.Zstd.Backward.Deferred

inductive Pattern where
  | nil
  | one (a : Nat) (x last : Bool)
  | two (a b : Nat) (x y last : Bool)
  | three (a b c : Nat) (x y z last reverse : Bool)
  deriving DecidableEq, BEq, Repr, Inhabited

namespace Pattern

def targets : Pattern → List Nat
  | .nil => []
  | .one a .. => [a]
  | .two a b .. => [a,b]
  | .three a b c .. => [a,b,c]

def Valid (s : Pattern) := s.targets.Nodup

instance (s : Pattern) : Decidable s.Valid := by
  unfold Valid
  cases s <;> simp [targets] <;> infer_instance

def book : Pattern → Pending
  | .nil => []
  | .one a x t => [⟨.zero,a,x,t⟩]
  | .two a b x y t => [⟨.zero,a,x,false⟩,⟨.one a,b,y,t⟩]
  | .three a b c x y z t f => [⟨.zero,a,x,false⟩,⟨.one a,b,y,false⟩,
      ⟨if f then .two a b else .two b a,c,z,t⟩]

def read : Pending → Pattern
  | [] => .nil
  | [a] => .one a.target a.positive a.last
  | [a,b] => .two a.target b.target a.positive b.positive b.last
  | a::b::c::_ => .three a.target b.target c.target a.positive b.positive c.positive c.last
      (decide (c.prior = .two a.target b.target))

theorem target_list (s : Pattern) : s.book.map Entry.target = s.targets := by
  cases s <;> rfl

theorem roundtrip {s : Pattern} (ok : s.Valid) : read s.book = s := by
  cases s with
  | nil | one | two => rfl
  | three a b c x y z t f =>
    have ne : a ≠ b := by simp [Valid,targets] at ok;grind
    cases f <;> simp [book,read,ne,Ne.symm ne]

theorem injective {s t : Pattern} (a : s.Valid) (b : t.Valid) (eq : s.book = t.book) :
    s = t := (roundtrip a).symm.trans ((congrArg read eq).trans (roundtrip b))

theorem legal {s : Pattern} (ok : s.Valid) : Ordered s.book := by
  cases s
  case' three _ _ _ _ _ _ _ f => cases f
  all_goals simp [Valid,targets,Ordered,book,Earlier,Entry.Valid,Prior.valid,Prior.has] at *
  all_goals grind

end Pattern
end RCompress.Zstd.Backward.Deferred
