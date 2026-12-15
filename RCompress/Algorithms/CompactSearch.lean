import RCompress.Algorithms.CompactResponses

namespace RCompress.Deflate.Describe.Number.Cache.Packed
open Joint

def request (r : Nat) (t : Cells) (g : Bank) (h : Head) : Option Joint.Choice := do
  let budget := headBits r h
  if budget ≤ 128 then
    let candidate ← cell t (128-budget)
    let fee ← lookup g h.1 h.2.2 h.2.1
    return attach r h fee candidate
  else none

def row (bs : List Batch) (r : Nat) :=
  let t := solveTable (Finite.All.rates bs r) symbols
  let g := bank bs r
  heads.filterMap (request r t g)

def pick (bs : List Batch) :=
  ((List.range 8).flatMap (row bs)).minOn? Joint.Choice.price

attribute [local irreducible] solveTable heads

variable {b : Dynamic.Books}

theorem same_row (count : Dynamic.CountsOK b) {r : Nat} (cap : r < 8) :
    row (batches (input b)) r = Joint.fixed (batches (input b)) r := by
  let bs := batches (input b)
  let t := solveTable (rates bs r) symbols
  have eq (xs : List Head) (sub : xs ⊆ heads) :
      xs.filterMap (request r t (bank bs r)) = xs.filterMap (Joint.complete bs r t) := by
    induction xs with
    | nil => rfl
    | cons h xs ih =>
      obtain ⟨s,l,d⟩ := h
      obtain ⟨fst,mid,last⟩ := heads_iff.mp (sub List.mem_cons_self)
      have same : request r t (bank bs r) (s,l,d) = Joint.complete bs r t (s,l,d) := by
        simp only [request,Joint.complete,bs,table count cap fst last mid]
      rw [List.filterMap_cons,List.filterMap_cons,same,ih (fun _ hit => sub (List.mem_cons_of_mem _ hit))]
  rw [row,Finite.All.rates_eq]
  exact eq heads (List.Subset.refl _)

theorem pick_eq (count : Dynamic.CountsOK b) :
    pick (batches (input b)) = Finite.All.search (batches (input b)) := by
  rw [pick,Finite.All.search_eq,Joint.search,Joint.options]
  have same : (List.range 8).map (row (batches (input b))) =
      (List.range 8).map (Joint.fixed (batches (input b))) :=
    List.map_congr_left fun _ mem => same_row count (List.mem_range.mp mem)
  simp only [List.flatMap_def,same]

end RCompress.Deflate.Describe.Number.Cache.Packed
