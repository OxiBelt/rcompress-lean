import RCompress.Algorithms.RunColumns

namespace RCompress.Deflate.Describe.Finite.All
open Joint

def complete (bs : List Batch) (r : Nat) (t : Cells) (h : Head) : Option Choice := do
  let budget := headBits r h
  if budget ≤ 128 then
    let x ← cell t (128-budget)
    let fee ← zeros bs r h.1 h.2.1 h.2.2
    return attach r h fee x
  else none

def fixed (bs : List Batch) (r : Nat) :=
  let t := solveTable (rates bs r) symbols
  heads.filterMap (complete bs r t)

def search (bs : List Batch) := ((List.range 8).flatMap (fixed bs)).minOn? Choice.price

attribute [local irreducible] heads solveTable

theorem complete_eq (bs : List Batch) (r : Nat) (t : Cells) :
    complete bs r t = Joint.complete bs r t := by
  funext h
  simp only [complete,zeros_eq,Joint.complete]

theorem fixed_eq (bs : List Batch) (r : Nat) : fixed bs r = Joint.fixed bs r := by
  rw [fixed,rates_eq,complete_eq]
  rfl

theorem search_eq (bs : List Batch) : search bs = Joint.search bs := by
  rw [search,show fixed bs = Joint.fixed bs from funext (fixed_eq bs)]
  rfl

end RCompress.Deflate.Describe.Finite.All
