import RCompress.Cost.PairSchedule

namespace RCompress.Deflate.Describe.Number.Cache

abbrev Curve := Nat → Option Nat

/-- w is the total number of zero positions, z the number of runs. -/
structure Regular (w z : Nat) (f : Curve) : Prop where
  absent : ∀ a, f 0 = some a → a ≤ 7*w
  uniform : ∀ i, 1 ≤ i → i ≤ 7 → (f i).isSome = (f 1).isSome
  increasing : ∀ i, 1 ≤ i → i ≤ 6 → ∀ a b, f i = some a → f (i+1) = some b → a ≤ b
  first : ∀ a b, f 1 = some a → f 2 = some b →
    12*(b-a) ≤ w+z ∧ 8*(b-a) ≤ a ∧ a+69*(b-a) ≤ 7*w
  concave : ∀ i, 1 ≤ i → i ≤ 5 → ∀ a b c,
    f i = some a → f (i+1) = some b → f (i+2) = some c → a+c ≤ 2*b

def sum (f g : Curve) : Curve := fun i => Joint.plus (f i) (g i)

theorem blank : Regular 0 0 (fun _ => some 0) := by
  constructor <;> simp

theorem Regular.add {w z x y : Nat} {f g : Curve} (a : Regular w z f) (b : Regular x y g) :
    Regular (w+x) (z+y) (sum f g) := by
  constructor
  · intro t hit
    obtain ⟨u,v,hu,hv,rfl⟩ := Joint.plus_some.mp hit
    have := a.absent _ hu
    have := b.absent _ hv
    omega
  · intro i lo hi
    have left := a.uniform _ lo hi
    have right := b.uniform _ lo hi
    unfold sum Joint.plus
    cases eq : f i <;> cases eq' : g i <;> cases l : f 1 <;> cases r : g 1 <;>
      simp [eq,eq',l,r] at left right ⊢
  · intro i lo hi m n s t
    obtain ⟨_,_,u,v,rfl⟩ := Joint.plus_some.mp s
    obtain ⟨_,_,r,q,rfl⟩ := Joint.plus_some.mp t
    exact Nat.add_le_add (a.increasing _ lo hi _ _ u r) (b.increasing _ lo hi _ _ v q)
  · intro m n s t
    obtain ⟨_,_,u,v,rfl⟩ := Joint.plus_some.mp s
    obtain ⟨_,_,r,q,rfl⟩ := Joint.plus_some.mp t
    have := a.first _ _ u r
    have := b.first _ _ v q
    omega
  · intro i lo hi m n k s t j
    obtain ⟨_,_,u,v,rfl⟩ := Joint.plus_some.mp s
    obtain ⟨_,_,r,q,rfl⟩ := Joint.plus_some.mp t
    obtain ⟨_,_,l,h,rfl⟩ := Joint.plus_some.mp j
    have := a.concave _ lo hi _ _ _ u r l
    have := b.concave _ lo hi _ _ _ v q h
    omega

end RCompress.Deflate.Describe.Number.Cache
