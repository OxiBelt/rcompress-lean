import RCompress.Formats.Shared.Search.Trade.FrontierReduction

namespace RCompress.Shared.Search.Trade
open Brotli Share

def bankCurve (d : Dictionary) (n : Nat) (xs : List Bytes) :=
  curve (band d n).size n xs (jobs d.transforms)

theorem fullBank {d : Dictionary} {n : Nat} {xs : List Bytes} (c : Bill) :
    c ∈ (bankCurve d n xs).map Point.bill ↔
      Bill.Efficient (Valid (model (band d n).size n xs) (jobs d.transforms)) c :=
  exact (uniqueJobs _) c

theorem noRequests {w n : Nat} {xs : List Bytes} {js : List Job}
    (inactive : ∀ j ∈ js, Pricing.demand n xs j = 0) :
    measure (model w n xs) js direct = .zero := by
  have none (ys : List Job) : ¬ Share.active direct ys := by simp [Share.uses,direct]
  have blank (f : Family) (ys : List Job) (sub : ys ⊆ js) :
      variableCost (model w n xs f) direct ys = .zero := by
    induction ys with
    | nil => rfl
    | cons j ys ih =>
      have cold := inactive j (sub List.mem_cons_self)
      rw [variableCost,ih (fun _ h => sub (List.mem_cons_of_mem _ h)),Bill.right]
      unfold model
      split <;> simp [direct,cold,Bill.zero]
  unfold measure
  generalize families js = fs
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [totalCost,ih,familyCost,ite_eq_right (none _),
      blank _ _ (fun _ h => (byKey.mp h).1),Bill.left,Bill.right]

theorem cold {d : Dictionary} {n : Nat} {xs : List Bytes}
    (inactive : ∀ j ∈ jobs d.transforms, Pricing.demand n xs j = 0) (c : Bill) :
    c ∈ (bankCurve d n xs).map Point.bill ↔ c = .zero := by
  have live : Valid (model (band d n).size n xs) (jobs d.transforms) .zero :=
    ⟨direct,noRequests inactive⟩
  rw [fullBank]
  constructor
  · exact fun e => e.2 _ live (Bill.free _)
  · rintro rfl
    exact ⟨live,fun b _ h => (Bill.free b).antisymm h⟩

theorem enough {d : Dictionary} {n : Nat} {xs : List Bytes}
    (long : ∀ x ∈ xs, 541 < x.length) (ok : wellFormed d) (hi : n ≤ 31)
    (c : Bill) : c ∈ (bankCurve d n xs).map Point.bill ↔ c = .zero := by
  apply cold
  intro j h
  rw [Pricing.demand,List.length_eq_zero_iff,List.filter_eq_nil_iff]
  intro y mem live
  obtain ⟨pos,core,out,len⟩ := (Pricing.gate n j y).mp live
  have width : j.shape.family.extent n ≤ n := by rw [Length.measure];omega
  have fee := long _ mem
  have row : j.rows ≠ [] := by
    intro empty
    have all : ∀ ts : List (Transform × Nat), ∀ k ∈
      ts.foldr (fun (t,i) js => Search.put (classify t).1 ((classify t).2,i) js) [], k.rows ≠ [] := by
      have push (f : Class) (r : Row) (js : List Job) (old : ∀ k ∈ js, k.rows ≠ []) :
          ∀ k ∈ Search.put f r js, k.rows ≠ [] := by
        induction js with
        | nil => simp [Search.put]
        | cons a js ih =>
          obtain ⟨one,rest⟩ := List.forall_mem_cons.mp old
          rw [Search.put];split
          · exact List.forall_mem_cons.mpr ⟨by simp,rest⟩
          · exact List.forall_mem_cons.mpr ⟨one,ih rest⟩
      intro ts
      induction ts with
      | nil => simp
      | cons t ts ih => rw [List.foldr_cons];exact push _ _ _ ih
    exact all d.transforms.toList.zipIdx j h empty
  obtain ⟨⟨p,i⟩,atRank⟩ := List.exists_mem_of_ne_nil _ row
  obtain ⟨t,found,e⟩ := (partition ..).mp ⟨j,h,rfl,atRank⟩
  have valid := ok.2.2.2 t (Array.mem_of_getElem? found)
  have eq := recoverTransform t
  rw [e] at eq
  rw [← eq] at valid
  change j.shape.lead.length+j.shape.trail.length ≤ 510 at valid
  rw [out,List.length_append,List.length_append,len] at fee
  omega

end RCompress.Shared.Search.Trade
