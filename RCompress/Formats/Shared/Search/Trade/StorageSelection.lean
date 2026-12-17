import RCompress.Formats.Shared.Search.Trade.MapReservations

namespace RCompress.Shared.Search.Trade
open Brotli Share

def eligible (ts : Tariffs) (js : List Job) (cap : Nat) :=
  (frontier ts js).filter fun p => decide (p.bill.bits ≤ cap)

def under (ts : Tariffs) (js : List Job) (cap : Nat) (score : Bill → Nat) :=
  (eligible ts js cap).minOn? (fun p => score p.bill)

def respects (score : Bill → Nat) := ∀ a b : Bill, a.Fits b → score a ≤ score b

def preference (s q : Nat) (p : Bill) := s*p.setup+q*p.work

theorem preferred (s q : Nat) : respects (preference s q) := fun _ _ fit =>
  Nat.add_le_add (Nat.mul_le_mul_left _ fit.1) (Nat.mul_le_mul_left _ fit.2.1)

variable {ts : Tariffs} {js : List Job} {cap : Nat} {p : Point} {score : Bill → Nat}

theorem witness (sel : Selection) (size : (measure ts js sel).bits ≤ cap) :
    ∃ q ∈ eligible ts js cap, q.bill.Fits (measure ts js sel) := by
  obtain ⟨q,mem,le⟩ := available ts js sel
  exact ⟨_,List.mem_filter.mpr ⟨mem,decide_eq_true (Nat.le_trans le.2.2 size)⟩,le⟩

theorem feasible (ok : js.Nodup) :
    (under ts js cap score).isSome ↔ ∃ sel, (measure ts js sel).bits ≤ cap := by
  constructor
  · rw [Option.isSome_iff_exists]
    rintro ⟨x,win⟩
    have mem : x ∈ eligible ts js cap := List.minOn?_mem win
    obtain ⟨entry,fit⟩ := List.mem_filter.mp mem
    exact ⟨_,by rw [readback ok entry];exact of_decide_eq_true fit⟩
  · rintro ⟨sel,fit⟩
    obtain ⟨_,seen,_⟩ := witness sel fit
    exact List.isSome_minOn?_of_mem seen

theorem capped (ok : js.Nodup) (order : respects score) (win : under ts js cap score = some p) :
    measure ts js (restore p) = p.bill ∧ p.bill.bits ≤ cap ∧
    ∀ sel, (measure ts js sel).bits ≤ cap → score p.bill ≤ score (measure ts js sel) := by
  unfold under at win
  obtain ⟨entry,fit⟩ := List.mem_filter.mp (List.minOn?_mem win)
  refine ⟨readback ok entry,of_decide_eq_true fit,?_⟩
  intro sel size
  obtain ⟨q,mem,le⟩ := witness sel size
  have price := List.apply_get_minOn?_le_of_mem (f := fun q => score q.bill) mem
  rw [Option.get_of_eq_some _ win] at price
  exact Nat.le_trans price (order _ _ le)

def direct : Selection := fun _ => .scan

theorem noStorage (w n : Nat) (targets : List Bytes) (js : List Job) :
    (measure (model w n targets) js direct).bits = 0 := by
  have closed (ys : List Job) : ¬Share.active direct ys := by simp [Share.uses,direct]
  have free (f : Family) (ys : List Job) :
      (variableCost (model w n targets f) direct ys).bits = 0 := by
    induction ys with
    | nil => rfl
    | cons j ys ih =>
      rw [variableCost,Bill.add]
      simp only [ih,Nat.add_zero,direct]
      unfold model;split <;> rfl
  unfold measure
  generalize families js = fs
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [totalCost,familyCost,closed,Bill.add,free,ih,Bill.zero]

theorem always (b : Bank) (n : Nat) (targets : List Bytes) (ts : Array Transform)
    (cap : Nat) (score : Bill → Nat) :
    (under (model b.size n targets) (jobs ts) cap score).isSome :=
  (feasible (uniqueJobs ts)).mpr ⟨direct,by rw [noStorage];omega⟩

def adapt (targets : List Bytes) (cap : Nat) (score : Bill → Nat) : Strategy := fun b n jobs =>
  match under (model b.size n targets) jobs cap score with
  | none => direct
  | some x => restore x

theorem adaptive (b : Bank) (n : Nat) (targets : List Bytes) (ops : Array Transform)
    (cap : Nat) (score : Bill → Nat) (order : respects score) :
    let js := jobs ops
    let cost := measure (model b.size n targets) js
    let win := adapt targets cap score b n js
    (cost win).bits ≤ cap ∧
      ∀ sel, (cost sel).bits ≤ cap → score (cost win) ≤ score (cost sel) := by
  obtain ⟨q,h⟩ := Option.isSome_iff_exists.mp (always b n targets ops cap score)
  obtain ⟨actual,low,optimal⟩ := capped (uniqueJobs ops) order h
  simp only [adapt,h,actual]
  exact ⟨low,optimal⟩

end RCompress.Shared.Search.Trade
