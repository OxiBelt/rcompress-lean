import RCompress.Cost.DualHeader

namespace RCompress.Brotli.Run.Dual

structure Line where
  intercept : Nat
  slots : Nat
  deriving Inhabited, Repr, DecidableEq, BEq

def Line.value (l : Line) (p : Nat) := l.intercept + p*l.slots
def Line.join (l r : Line) := Line.mk (l.intercept+r.intercept) (l.slots+r.slots)

/-- A finite minimum of sums of affine costs, kept in factored form. -/
inductive Curve where
  | leaf (l : Line)
  | add (x y : Curve)
  | choose (x y : Curve)
  deriving Inhabited

def Curve.value (p : Nat) : Curve → Nat
  | .leaf l => l.value p
  | .add x y => value p x + value p y
  | .choose x y => min (value p x) (value p y)

def tangent (p : Nat) : Curve → Line
  | .leaf l => l
  | .add x y => (tangent p x).join (tangent p y)
  | .choose x y =>
    let a := tangent p x
    let b := tangent p y
    if a.value p ≤ b.value p then a else b

theorem combined (l r : Line) (p : Nat) :
    (l.join r).value p = l.value p + r.value p := by
  simp only [Line.join,Line.value,Nat.mul_add];omega

theorem support (c : Curve) (p : Nat) :
    (tangent p c).value p = c.value p ∧ ∀ j, c.value j ≤ (tangent p c).value j := by
  induction c with
  | leaf => exact ⟨rfl,fun _ => Nat.le_refl _⟩
  | add x y left right =>
    rw [tangent]
    exact ⟨by rw [combined,left.1,right.1,Curve.value],
      fun j => by rw [Curve.value,combined];exact Nat.add_le_add (left.2 j) (right.2 j)⟩
  | choose x y left right =>
    rw [tangent]
    split
    · exact ⟨by rw [Curve.value];omega,fun j =>
        Nat.le_trans (Nat.min_le_left ..) (left.2 j)⟩
    · exact ⟨by rw [Curve.value];omega,fun j =>
        Nat.le_trans (Nat.min_le_right ..) (right.2 j)⟩

def menu (f : Nat → Curve) : Curve :=
  .choose (f 0) (.choose (f 1) (.choose (f 2) (.choose (f 3) (.choose (f 4) (f 5)))))

theorem value_menu (f : Nat → Curve) (p : Nat) :
    (menu f).value p = least (fun d => (f d).value p) := by
  simp only [menu,Curve.value,least,show List.range 6 = [0,1,2,3,4,5] by rfl,List.map_cons,
    List.map_nil,List.min?_cons,List.min?_nil,Option.elim_some,Option.elim_none,Option.getD_some]

def Curve.work : Curve → Nat
  | .leaf _ => 1
  | .add x y | .choose x y => x.work + y.work

theorem menu_work (f : Nat → Curve) {k : Nat} (same : ∀ i, (f i).work = k) :
    (menu f).work = 6*k := by
  simp only [menu,Curve.work,same];omega

end RCompress.Brotli.Run.Dual
