import RCompress.Formats.Shared.Search.Trade.PlanWitness

namespace RCompress.Shared.Search.Trade
open Brotli Share

variable {ts : Tariffs} {js : List Job}

theorem cost_iff (ok : js.Nodup) (b : Bill) :
    b ∈ (frontier ts js).map Point.bill ↔ Bill.Efficient (Valid ts js) b := by
  rw [List.mem_map]
  constructor
  · rintro ⟨p,mem,rfl⟩
    refine ⟨⟨restore p,readback ok mem⟩,?_⟩
    rintro _ ⟨sel,rfl⟩ le
    obtain ⟨q,h,low⟩ := available ts js sel
    have eq := separated (program ts js).unique h mem (low.trans le)
    subst q
    exact low.antisymm le
  · rintro ⟨⟨sel,rfl⟩,best⟩
    obtain ⟨p,mem,le⟩ := available ts js sel
    exact ⟨p,mem,(best _ ⟨_,readback ok mem⟩ le).symm⟩

theorem fewerPoints : ((frontier ts js).map (fun p => (p.bill.setup,p.bill.work))).Nodup := by
  apply List.pairwise_map.mpr
  have h := (program ts js).unique
  apply List.Pairwise.imp _ h
  intro p q sep eq
  simp only [Separate,Bill.Fits] at sep
  simp only [Prod.mk.injEq] at eq
  omega

theorem bound {u v : Nat}
    (setup : ∀ p ∈ frontier ts js, p.bill.setup ≤ u)
    (work : ∀ p ∈ frontier ts js, p.bill.work ≤ v) :
    (frontier ts js).length ≤ (u+1)*(v+1) := by
  let expand := fun a : Nat => (List.range (v+1)).map (Prod.mk a)
  let grid := (List.range (u+1)).flatMap expand
  have card (xs : List Nat) : (xs.flatMap expand).length = xs.length*(v+1) := by
    induction xs with
    | nil => simp
    | cons i rest ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
      simp [expand,Nat.add_comm]
  have sub : (frontier ts js).map (fun p => (p.bill.setup,p.bill.work)) ⊆ grid := by
    intro p mem
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp mem
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (setup _ h)),
      List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (work _ h)),rfl⟩⟩
  simpa only [grid,card,List.length_map,List.length_range] using
    fewerPoints.length_le_of_subset sub

theorem dictionary (ts : Tariffs) (ops : Array Transform) (cost : Bill) :
    cost ∈ (frontier ts (jobs ops)).map Point.bill ↔
      Bill.Efficient (Valid ts (jobs ops)) cost :=
  cost_iff (uniqueJobs ops) cost

end RCompress.Shared.Search.Trade
