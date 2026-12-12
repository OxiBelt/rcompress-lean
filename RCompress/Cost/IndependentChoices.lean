import RCompress.Algorithms.ThreeLabels
import RCompress.Formats.Zstd.Sizing

namespace RCompress.Zstd.Quotient
open FSE RCompress.Zstd.Seq

/-- The only information needed for pricing a nonempty suffix is
    its two length classes and the accumulated cost. -/
def Label.push (q : Sequence) (l : Label) : Label :=
  let next := applySymbols (codes q) l.state
  ⟨next.1,8*q.literals + extra q + next.2 + l.bits⟩

theorem Label.push_monotone {u v : Label} {q : Sequence} (a : u.state.Valid)
    (b : v.state.Valid) (active : Defaultable q) (le : u.le v) :
    (u.push q).le (v.push q) := by
  have bound := (step_bound a b active).2.2
  simp only [push,Label.le] at le ⊢
  omega

structure Axis where
  cls : Nat
  bits : Nat

def Axis.rank (x : Axis) := 4*x.bits + x.cls

def product (x y : Axis) (fixed : Nat) : Label :=
  ⟨⟨x.cls,y.cls⟩,x.bits+y.bits+fixed⟩

theorem coordinate {x y : Axis} (small : y.cls < 4) (le : x.rank ≤ y.rank) :
    x.bits + penalty x.cls y.cls ≤ y.bits := by
  unfold Axis.rank at le
  unfold penalty
  split <;> omega

/-- When all pairs of two independent decisions are feasible, one
    combined choice covers the full product for every continuation.
    Coupling the decisions at a cut can require all three labels. -/
theorem independent (xs ys : List Axis) (a : xs ≠ []) (b : ys ≠ [])
    (ll : ∀ x ∈ xs, x.cls < 4) (ml : ∀ y ∈ ys, y.cls < 3) (fixed : Nat) :
    ∃ x ∈ xs, ∃ y ∈ ys, ∀ u ∈ xs, ∀ v ∈ ys,
      (product x y fixed).NoWorse (product u v fixed) := by
  let x := xs.minOn Axis.rank a
  let y := ys.minOn Axis.rank b
  have xm : x ∈ xs := List.minOn_mem
  have ym : y ∈ ys := List.minOn_mem
  refine ⟨x,xm,y,ym,?_⟩
  intro u um v vm
  have first := coordinate (x := x) (ll _ um) (List.apply_minOn_le_of_mem um)
  have second := coordinate (x := y) (Nat.lt_succ_of_lt (ml _ vm)) (List.apply_minOn_le_of_mem vm)
  apply (dominates ⟨ll x xm,ml y ym⟩ ⟨ll u um,ml v vm⟩).mp
  simp only [product,Label.le,gap]
  omega

end RCompress.Zstd.Quotient
