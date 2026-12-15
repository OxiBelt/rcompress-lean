import RCompress.Algorithms.ResponseTable

namespace RCompress.Deflate.Describe.Number.Cache
open Joint

def request (r : Nat) (t : Cells) (grid : Grid) (h : Head) : Option Joint.Choice := do
  let budget := headBits r h
  if budget ≤ 128 then
    let candidate ← cell t (128-budget)
    let fee ← access grid h.1 h.2.2 h.2.1
    return attach r h fee candidate
  else none

def row (bs : List Batch) (r : Nat) :=
  let t := solveTable (Finite.All.rates bs r) symbols
  let g := precompute bs r
  heads.filterMap (request r t g)

def pick (bs : List Batch) :=
  ((List.range 8).flatMap (row bs)).minOn? Joint.Choice.price

attribute [local irreducible] solveTable heads

theorem equality_row (bs : List Batch) (r : Nat) : row bs r = Joint.fixed bs r := by
  let t := solveTable (rates bs r) symbols
  have eq (xs : List Head) (sub : xs ⊆ heads) :
      xs.filterMap (request r t (precompute bs r)) = xs.filterMap (Joint.complete bs r t) := by
    induction xs with
    | nil => rfl
    | cons h xs ih =>
      obtain ⟨s,l,d⟩ := h
      obtain ⟨fst,mid,last⟩ := heads_iff.mp (sub List.mem_cons_self)
      have same : request r t (precompute bs r) (s,l,d) = Joint.complete bs r t (s,l,d) := by
        simp only [request,Joint.complete,lookup bs r fst last mid]
      rw [List.filterMap_cons,List.filterMap_cons,same,ih (fun _ hit => sub (List.mem_cons_of_mem _ hit))]
  rw [row,Finite.All.rates_eq]
  exact eq heads (List.Subset.refl _)

theorem pick_eq (bs : List Batch) : pick bs = Finite.All.search bs := by
  rw [pick,show row bs = Joint.fixed bs from funext (equality_row bs),Finite.All.search_eq]
  rfl

end RCompress.Deflate.Describe.Number.Cache
