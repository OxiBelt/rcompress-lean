import RCompress.Formats.Shared.Search.Trade.DirectoryCost

namespace RCompress.Shared.Search.Trade
open Brotli Share

def place (x : Point) (xs : List Point) : List Point :=
  if xs.any (fun q => decide (q.bill.Fits x.bill)) then xs
  else x :: xs.filter fun q => decide (¬x.bill.Fits q.bill)

def thin (xs : List Point) := xs.foldr place []

theorem stays (x : Point) (xs : List Point) : place x xs ⊆ x::xs := by
  intro q h
  rw [place] at h
  split at h
  · exact List.mem_cons_of_mem _ h
  · rcases List.mem_cons.mp h with rfl|more
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.mp more).1

theorem fresh (x : Point) {xs : List Point} (ok : Clean xs) : Clean (place x xs) := by
  unfold Clean at *
  rw [place]
  split
  · exact ok
  next no =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,List.Pairwise.filter _ ok⟩
    intro q mem
    obtain ⟨inList,ne⟩ := List.mem_filter.mp mem
    exact ⟨of_decide_eq_true ne,fun fit =>
      no (List.any_eq_true.mpr ⟨q,inList,decide_eq_true fit⟩)⟩

theorem guarded (x : Point) (xs : List Point) {q : Point} (mem : q ∈ x::xs) :
    ∃ y ∈ place x xs, y.bill.Fits q.bill := by
  rw [place]
  split
  next keep =>
    rcases List.mem_cons.mp mem with rfl|m
    · obtain ⟨y,h,f⟩ := List.any_eq_true.mp keep
      exact ⟨y,h,of_decide_eq_true f⟩
    · exact ⟨q,m,Bill.Fits.refl _⟩
  next =>
    by_cases hit : x.bill.Fits q.bill
    · exact ⟨x,List.mem_cons_self,hit⟩
    rcases List.mem_cons.mp mem with rfl|m
    · exact (hit (Bill.Fits.refl _)).elim
    · exact ⟨_,List.mem_cons_of_mem _
        (List.mem_filter.mpr ⟨m,decide_eq_true hit⟩),Bill.Fits.refl _⟩

theorem clean (xs : List Point) : Clean (thin xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact fresh x ih

theorem subset (xs : List Point) : thin xs ⊆ xs := by
  induction xs with
  | nil => exact List.Subset.refl _
  | cons x xs ih =>
    intro q h
    rcases List.mem_cons.mp (stays x (thin xs) h) with rfl|m
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih m)

theorem covers {x : Point} {xs : List Point} (h : x ∈ xs) :
    ∃ y ∈ thin xs, y.bill.Fits x.bill := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · exact guarded _ _ List.mem_cons_self
    · obtain ⟨p,inList,hp⟩ := ih tail
      obtain ⟨r,seen,hr⟩ := guarded z (thin zs) (List.mem_cons_of_mem _ inList)
      exact ⟨_,seen,hr.trans hp⟩

end RCompress.Shared.Search.Trade
