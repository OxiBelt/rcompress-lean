import RCompress.Formats.Shared.Search.Trade.ReducedFamilies

namespace RCompress.Shared.Search.Trade
open Brotli Share

def curve (w n : Nat) (xs : List Bytes) (js : List Job) :=
  (compressed w n xs js).solve

variable {w n : Nat} {xs : List Bytes} {js : List Job} {p : Point}

theorem identical (w n : Nat) (xs : List Bytes) (js : List Job) (c : Bill) :
    c ∈ (curve w n xs js).map Point.bill ↔
    c ∈ (frontier (model w n xs) js).map Point.bill := by
  rw [List.mem_map,List.mem_map]
  exact ((represent w n xs js).exact c).trans ((program _ _).efficient c).symm

theorem exact (ok : js.Nodup) (c : Bill) :
    c ∈ (curve w n xs js).map Point.bill ↔ Bill.Efficient (Valid (model w n xs) js) c :=
  (identical ..).trans (cost_iff ok c)

theorem realizesPoint (ok : js.Nodup) (mem : p ∈ curve w n xs js) :
    measure (model w n xs) js (restore p) = p.bill := by
  have ef := (exact ok (w := w) (n := n) (xs := xs) _).mp (List.mem_map.mpr ⟨_,mem,rfl⟩)
  have used := (represent w n xs js).support.valid p mem
  exact (ef.2 _ ⟨restore p,rfl⟩ (upper ok used)).symm

theorem newCover (w n : Nat) (xs : List Bytes) (js : List Job) (sel : Selection) :
    ∃ q ∈ curve w n xs js, q.bill.Fits (measure (model w n xs) js sel) := by
  obtain ⟨q,mem,low⟩ := available (model w n xs) js sel
  have spot := (identical w n xs js q.bill).mpr (List.mem_map.mpr ⟨_,mem,rfl⟩)
  obtain ⟨p,h,eq⟩ := List.mem_map.mp spot
  exact ⟨p,h,eq.symm ▸ low⟩

def chooseAt (w n : Nat) (xs : List Bytes) (js : List Job) (cap : Nat)
    (score : Bill → Nat) :=
  ((curve w n xs js).filter (fun p => decide (p.bill.bits ≤ cap))).minOn?
    (fun p => score p.bill)

theorem canBuy (w n : Nat) (xs : List Bytes) (js : List Job) (cap : Nat)
    (score : Bill → Nat) : (chooseAt w n xs js cap score).isSome := by
  obtain ⟨q,mem,le⟩ := newCover w n xs js direct
  have bound := le.2.2
  rw [noStorage] at bound
  exact List.isSome_minOn?_of_mem (List.mem_filter.mpr ⟨mem,decide_eq_true (by omega)⟩)

def select (xs : List Bytes) (cap : Nat) (score : Bill → Nat) : Strategy := fun b n js =>
  restore ((chooseAt b.size n xs js cap score).get (canBuy ..))

theorem selectOptimal (w n : Nat) (xs : List Bytes) (js : List Job)
    (cap : Nat) (score : Bill → Nat) (ok : js.Nodup) (order : respects score) :
    let cost := measure (model w n xs) js
    let p := (chooseAt w n xs js cap score).get (canBuy ..)
    cost (restore p) = p.bill ∧ p.bill.bits ≤ cap ∧
      ∀ sel, (cost sel).bits ≤ cap → score p.bill ≤ score (cost sel) := by
  let chosen := chooseAt w n xs js cap score
  let picked := chosen.get (canBuy ..)
  have eq : chooseAt w n xs js cap score = some picked := (Option.some_get _).symm
  unfold chooseAt at eq
  obtain ⟨mem,under⟩ := List.mem_filter.mp (List.minOn?_mem eq)
  refine ⟨realizesPoint ok mem,of_decide_eq_true under,?_⟩
  intro sel fits
  obtain ⟨q,m,le⟩ := newCover w n xs js sel
  have h : q ∈ (curve w n xs js).filter (fun p => decide (p.bill.bits ≤ cap)) :=
    List.mem_filter.mpr ⟨m,decide_eq_true (Nat.le_trans le.2.2 fits)⟩
  exact Nat.le_trans (List.apply_get_minOn?_le_of_mem (f := fun p => score p.bill) h)
    (order _ _ le)

end RCompress.Shared.Search.Trade
