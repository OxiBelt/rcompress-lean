import RCompress.Formats.Container.TradeWork

namespace RCompress.Container.Placement.Trade

def balanced (a : Site) := decide (a.left ≤ a.right)

def low (xs : List Site) := xs.filter balanced

def high (xs : List Site) := (xs.filter (fun a => !(balanced a))).reverse

structure Layout (xs : List Site) : Prop where
  order : xs.Pairwise OrderedPair
  amount : ∀ x ∈ xs, x.cost.queue = max x.left x.right

theorem live_layout (ps : List Piece) : Layout (live ps) :=
  ⟨ordered _,fun _ h => coherent h⟩

theorem forward_balance {x y : Site} (order : OrderedPair x y) (here : balanced x) :
    balanced y := by
  obtain ⟨_,_,l,r,_⟩ := order
  simp only [balanced,decide_eq_true_eq] at *
  omega

theorem together {xs : List Site} (order : xs.Pairwise OrderedPair) :
    (high xs).reverse ++ low xs = xs := by
  rw [high,List.reverse_reverse,low]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first,rf⟩ := List.pairwise_cons.mp order
    cases yes : balanced x with
    | false => simpa [yes] using congrArg (x::·) (ih rf)
    | true =>
      have all : ∀ y ∈ xs, balanced y := fun y mem => forward_balance (first y mem) yes
      have full := List.filter_eq_self.mpr all
      have none : (xs.filter (fun y => !(balanced y))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y h
        simp [all y h]
      simp [yes,full,none]

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade

variable {xs : List Site}

theorem early (ok : Layout xs) : Sweep.Rising Sweep.rotated (low xs) := by
  apply List.Pairwise.imp_of_mem _ (ok.order.sublist List.filter_sublist)
  intro x y hx hy ord
  obtain ⟨h₁,b₁⟩ := List.mem_filter.mp hx
  obtain ⟨h₂,b₂⟩ := List.mem_filter.mp hy
  obtain ⟨_,_,_,up,ab⟩ := ord
  refine ⟨(flip_order ..).mpr ab,?_⟩
  change x.cost.queue ≤ y.cost.queue
  rw [ok.amount x h₁,ok.amount y h₂]
  simp only [balanced,decide_eq_true_eq] at b₁ b₂
  omega

theorem late (ok : Layout xs) : Sweep.Rising Site.cost (high xs) := by
  rw [Sweep.Rising,high,List.pairwise_reverse]
  apply List.Pairwise.imp_of_mem _ (ok.order.sublist List.filter_sublist)
  intro x y hx hy ord
  obtain ⟨h₁,b₁⟩ := List.mem_filter.mp hx
  obtain ⟨h₂,b₂⟩ := List.mem_filter.mp hy
  obtain ⟨_,_,up,_,ab⟩ := ord
  refine ⟨ab,?_⟩
  rw [ok.amount y h₂,ok.amount x h₁]
  simp only [balanced,Bool.not_eq_true',decide_eq_false_iff_not] at b₁ b₂
  omega

theorem divide (ok : Layout xs) : Sweep.Separated (low xs) (high xs) := by
  refine ⟨early ok,late ok,?_⟩
  have ordered : ((high xs).reverse++low xs).Pairwise OrderedPair :=
    by rw [together ok.order];exact ok.order
  intro a ha b hb
  exact ((List.pairwise_append.mp ordered).2.2 b (List.mem_reverse.mpr hb) a ha).2.2.2.2

def efficient (xs : List Site) := Sweep.combine (low xs) (high xs)

theorem fast (ok : Layout xs) : efficient xs = Sweep.frontier xs := by
  rw [efficient,Sweep.exact (divide ok),together ok.order]

theorem work (ok : Layout xs) :
    let w := Sweep.traffic (low xs) (high xs)
    w.heads ≤ 2*(xs.length-1) ∧ w.pulled ≤ xs.length ∧ w.keys ≤ 5*xs.length := by
  have count := congrArg List.length (together ok.order)
  rw [List.length_append,List.length_reverse,Nat.add_comm] at count
  have h := Sweep.bound (low xs) (high xs)
  dsimp only at h
  rwa [count] at h

end RCompress.Container.Placement.Trade
