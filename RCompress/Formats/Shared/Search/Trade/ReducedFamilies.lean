import RCompress.Formats.Shared.Search.Trade.BinarySetup

namespace RCompress.Shared.Search.Trade
open Brotli Share

theorem Reduction.support {small full : Space} (r : Reduction small full) :
    Summary small.solve full.Has := by
  constructor
  · exact fun p h => r.subset p (small.represents.valid _ h)
  · intro p h
    obtain ⟨q,hq,a⟩ := r.cover _ h
    obtain ⟨u,keep,b⟩ := small.represents.complete q hq
    exact ⟨u,keep,b.trans a⟩

theorem Reduction.exact {small full : Space} (r : Reduction small full) (c : Bill) :
    (∃ p ∈ small.solve, p.bill = c) ↔ Bill.Efficient full.Reach c := by
  constructor
  · rintro ⟨p,mem,rfl⟩
    refine ⟨⟨p,r.support.valid _ mem,rfl⟩,?_⟩
    rintro _ ⟨q,h,rfl⟩ le
    obtain ⟨z,k,low⟩ := r.support.complete _ h
    have eq := separated small.unique k mem (low.trans le)
    subst z
    exact low.antisymm le
  · rintro ⟨⟨p,h,rfl⟩,least⟩
    obtain ⟨q,mem,le⟩ := r.support.complete p h
    exact ⟨q,mem,(least _ ⟨q,r.support.valid _ mem,rfl⟩ le).symm⟩

def fastFamily (t : Rate) (js : List Job) :=
  if Single js then binary t js else family t js

def compact (ts : Tariffs) (js : List Job) : List Family → Space
  | [] => empty
  | f::fs => .series (fastFamily (ts f) (members js f)) (compact ts js fs)

def compressed (w n : Nat) (out : List Bytes) (js : List Job) :=
  compact (model w n out) js (families js)

theorem represent (w n : Nat) (out : List Bytes) (js : List Job) :
    Reduction (compressed w n out js) (program (model w n out) js) := by
  unfold compressed program
  generalize families js = fs
  induction fs with
  | nil => exact Reduction.refl _
  | cons f fs ih =>
    rw [compact,forest]
    apply Reduction.series _ ih
    rw [fastFamily]
    split
    next h => exact smallFamily h w n out f
    next => exact Reduction.refl _

theorem crossSize (xs ys : List Point) : (cross xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons p ps ih =>
    rw [cross,List.flatMap_cons,List.length_append,List.length_map,← cross,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem sparseSize (w n : Nat) (out : List Bytes) {js : List Job} (sparse : Single js) :
    (compressed w n out js).expand.length = 2^(families js).length := by
  unfold compressed
  generalize families js = fs
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have all : Single (members js f) := fun j mem => sparse _ (byKey.mp mem).1
    rw [compact,fastFamily,ite_eq_left all,Space.expand,crossSize,ih,List.length_cons,
      Nat.pow_succ,Nat.mul_comm]
    rfl

end RCompress.Shared.Search.Trade
