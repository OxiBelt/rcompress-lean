import RCompress.Core.Demand

namespace RCompress.RMQ

/-- A mathematical log of earlier requests. It is absent at run time. -/
structure Seen (p : Plan) (a : Bank) (f : Values) (start top : Nat) (touched : Nat → Prop)
    : Prop extends Ready p a f start top where
  above : ∀ j, touched j → start ≤ j
  exact : ∀ j, Query p start top j → (found p a j ↔ touched j)

variable {p : Plan} {a : Bank} {f g : Values} {start top i j : Nat} {touched : Nat → Prop}

theorem empty (p : Plan) (f : Values) (start top : Nat) :
    Seen p (clear p top) f start top (fun _ => False) := by
  refine ⟨initial ..,by simp,?_⟩
  intro j q
  have := q.high
  simp [found,cell,clear,p.room];omega

theorem seen_again (o : Seen p a f start top touched) (q : Query p start top j) :
    Seen p (fetch p a f j).1 f start top (fun i => i = j ∨ touched i) := by
  refine ⟨(fetch_eq o.toReady q).1,?_,?_⟩
  · intro k h
    rcases h with rfl | was
    · exact q.low
    · exact o.above k was
  intro k v
  by_cases eq : k = j
  · subst k
    suffices found p (fetch p a f j).1 j from iff_of_true this (Or.inl rfl)
    rw [fetch];dsimp only
    split
    next hit => exact hit
    next =>
      have hi := (valid f j (p.group-1)).2.1
      have := p.positive
      simp [found,cell,o.size,p.room];omega
  · have diff : p.key j ≠ p.key k := by
      have a1 := q.low
      have a2 := q.near
      have b1 := v.low
      have b2 := v.near
      rcases Nat.lt_or_gt_of_ne eq with lt|gt
      · exact Ne.symm (Plan.apart v.aligned q.aligned lt (by omega))
      · exact Plan.apart q.aligned v.aligned gt (by omega)
    rw [or_iff_right eq,← o.exact _ v,fetch]
    dsimp only
    split <;> simp [found,cell,diff]

theorem descend (o : Seen p a f (i+1) top touched)
    (same : ∀ j, i < j → j ≤ top → f j = g j) :
    Seen p a g i top touched := by
  refine ⟨step o.toReady same,fun j was => Nat.le_of_lt (o.above j was),?_⟩
  intro j v
  by_cases lt : i < j
  · exact o.exact j ⟨v.aligned,lt,v.high,Nat.le_trans v.near (by omega)⟩
  · have no : ¬touched j := fun was => lt (o.above j was)
    have bad : ¬found p a j := by
      intro hit
      unfold found at hit
      rcases o.data _ (p.room j) with sentinel | ⟨r,_,ar,lo,_,eq⟩
      · have := v.high;omega
      have le := separated v.aligned ar (by omega)
      have := (valid f r (p.group-1)).1
      rw [eq] at hit;omega
    exact iff_of_false bad no

end RCompress.RMQ
