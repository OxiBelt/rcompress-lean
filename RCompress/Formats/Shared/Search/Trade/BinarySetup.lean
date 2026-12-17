import RCompress.Formats.Shared.Search.Trade.DictionaryFrontiers

namespace RCompress.Shared.Search.Trade
open Brotli Share

/-- An exact reduction need only supply a no-worse image of each
    removed plan. The retained proposals are actual alternatives. -/
structure Reduction (small full : Space) : Prop where
  subset : ∀ p, small.Has p → full.Has p
  cover : ∀ p, full.Has p → ∃ q, small.Has q ∧ q.bill.Fits p.bill

theorem Reduction.refl (x : Space) : Reduction x x :=
  ⟨fun _ h => h,fun p h => ⟨p,h,Bill.Fits.refl _⟩⟩

theorem Reduction.series {a b x y : Space}
    (left : Reduction a x) (right : Reduction b y) :
    Reduction (.series a b) (.series x y) := by
  constructor
  · rintro _ ⟨p,q,h,k,rfl⟩
    exact ⟨_,_,left.subset _ h,right.subset _ k,rfl⟩
  · rintro _ ⟨p,q,h,k,rfl⟩
    obtain ⟨i,hi,le⟩ := left.cover _ h
    obtain ⟨j,hj,low⟩ := right.cover _ k
    exact ⟨_,⟨_,_,hi,hj,rfl⟩,le.add low⟩

theorem Reduction.either {a b x y : Space}
    (left : Reduction a x) (right : Reduction b y) :
    Reduction (.either a b) (.either x y) := by
  constructor
  · intro p h
    exact Or.imp (left.subset p) (right.subset p) h
  · rintro p (h|h)
    · obtain ⟨q,mem,le⟩ := left.cover _ h
      exact ⟨_,.inl mem,le⟩
    · obtain ⟨q,mem,le⟩ := right.cover _ h
      exact ⟨_,.inr mem,le⟩

def binary (t : Rate) (js : List Job) : Space :=
  .either (.leaf (extreme t false js)) (.leaf ((Point.mk t.opening []).join (extreme t true js)))

theorem smallFamily {js : List Job} (single : Single js)
    (w n : Nat) (targets : List Bytes) (f : Family) :
    Reduction (binary (model w n targets f) js) (family (model w n targets f) js) := by
  let t := model w n targets f
  have fix (allow : Bool) :
      Reduction (.leaf (extreme t allow js)) (rows t allow js) := by
    constructor
    · rintro p (eq : p = _);subst p;exact present ..
    · intro p h
      exact ⟨_,rfl,singleCost single h⟩
  have paidOne : Reduction (.leaf ((Point.mk t.opening []).join (extreme t true js)))
      (.series (paid t) (rows t true js)) := by
    constructor
    · rintro p (eq : p = _);subst p
      exact ⟨_,_,rfl,present ..,rfl⟩
    · rintro _ ⟨x,y,a,b,rfl⟩
      change x = ⟨t.opening,[]⟩ at a
      subst x
      exact ⟨_,rfl,(Bill.Fits.refl _).add (singleCost single b)⟩
  exact (fix false).either paidOne

end RCompress.Shared.Search.Trade
