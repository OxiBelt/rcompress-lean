import RCompress.Formats.Container.TradeScan

namespace RCompress.Container.Placement.Trade.Sweep

def rotated (a : Site) := flip a.cost

/-- Each list starts at the smallest queue on that side of the
    crossing. Return survivors from larger physical offsets first. -/
def combine (low high : List Site) : List Site :=
  (compareWith Site.cost high low).reverse ++ compareWith rotated low high

def frontier (xs : List Site) := oracle Site.cost xs xs

def Efficient (xs : List Site) (a : Site) :=
  a ∈ xs ∧ ∀ b ∈ xs, ¬ Beats b.cost a.cost

structure Separated (low high : List Site) : Prop where
  left : Rising rotated low
  right : Rising Site.cost high
  earlier : ∀ a ∈ low, ∀ b ∈ high, Before a.cost b.cost

theorem swap_oracle (f g : Key) (a b xs : List Site)
    (scores : ∀ x y, Beats (f x) (f y) ↔ Beats (g x) (g y))
    (members : ∀ x, x ∈ a ↔ x ∈ b) :
    oracle f a xs = oracle g b xs := by
  apply List.filter_congr
  intro c _
  have test : veto f a c = veto g b c := by
    apply Bool.eq_iff_iff.mpr
    rw [veto_iff,veto_iff,Loses,Loses]
    exact exists_congr fun x => and_congr (members x) (scores x c)
  rw [test]

theorem all_iff {xs : List Site} {a : Site} :
    a ∈ frontier xs ↔ Efficient xs a := by
  rw [frontier,oracle,List.mem_filter]
  simp only [Bool.not_eq_true',Bool.eq_false_iff,Ne,veto_iff,Loses,Efficient]
  grind

end RCompress.Container.Placement.Trade.Sweep

namespace RCompress.Container.Placement.Trade.Sweep

variable {low high : List Site}

theorem exact (ok : Separated low high) :
    combine low high = frontier (high.reverse ++ low) := by
  have a := against ok.right (f := Site.cost) (ys := low)
    (List.Pairwise.imp (fun h => h.2) ok.left) ok.earlier
  have b := against ok.left (f := rotated) (ys := high)
    (List.Pairwise.imp (fun h => h.2) ok.right)
    (fun y hy x hx => (flip_order _ _).mpr (ok.earlier _ hx _ hy))
  have e := swap_oracle Site.cost Site.cost (low++high) (high.reverse++low) high
    (fun _ _ => Iff.rfl) (by simp [or_comm])
  have v := swap_oracle rotated Site.cost (high++low) (high.reverse++low) low
    (fun _ _ => flip_beats ..) (by simp)
  rw [combine,a,b,e,v]
  simp only [frontier,oracle,List.filter_append,List.filter_reverse]

theorem efficient (ok : Separated low high) (a : Site) :
    a ∈ combine low high ↔ Efficient (high.reverse++low) a := by
  rw [exact ok,all_iff]

theorem coverage (ok : Separated low high) :
    (combine low high).Sublist (high.reverse++low) := by
  rw [exact ok]
  exact List.filter_sublist

end RCompress.Container.Placement.Trade.Sweep
