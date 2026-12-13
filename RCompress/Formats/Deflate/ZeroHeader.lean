import RCompress.Algorithms.ZeroTiny

namespace RCompress.Deflate.Describe.Zeros
open RCompress.Deflate.Dynamic Joint

def attachFirst (r : Nat) (t : Cells) (grid : Index) (h : Head) :
    Option Joint.Choice := do
  let budget := headBits r h
  if budget ≤ 128 then
    let x ← cell t (128-budget)
    let fee ← grid.price h.1 h.2.1 h.2.2
    return attach r h fee x
  else none

def row (bs : List Batch) (r : Nat) :=
  let t := solveTable (rates bs r) symbols
  let grid := chooseIndex bs r
  heads.filterMap (attachFirst r t grid)

attribute [local irreducible] solveTable chooseIndex heads

theorem row_eq {bs : List Batch} (bound : Bound bs) (r : Nat) :
    row bs r = fixed bs r := by
  let t := solveTable (rates bs r) symbols
  have same (xs : List Head) (sub : xs ⊆ heads) :
      xs.filterMap (attachFirst r t (chooseIndex bs r)) = xs.filterMap (complete bs r t) := by
    induction xs with
    | nil => rfl
    | cons h xs ih =>
      obtain ⟨a,c,z⟩ := h
      obtain ⟨first,_,last⟩ := heads_iff.mp (sub List.mem_cons_self)
      have eq : attachFirst r t (chooseIndex bs r) (a,c,z) = complete bs r t (a,c,z) := by
        simp only [attachFirst,complete,index_eq bound r a c z first last]
      rw [List.filterMap_cons,List.filterMap_cons,eq,ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
  exact same heads (List.Subset.refl _)

def pick (bs : List Batch) :=
  ((List.range 8).flatMap (row bs)).minOn? Joint.Choice.price

theorem pick_eq {bs : List Batch} (bound : Bound bs) : pick bs = search bs := by
  have same : row bs = fixed bs := funext (row_eq bound)
  rw [pick,same]
  rfl

attribute [local irreducible] search pick

def winner (b : Books) : Option Proposal := do
  let x ← pick (batches (input b))
  Describe.prepare .complete b x.fields

theorem winner_eq {b : Books} (ok : CountsOK b) : winner b = Joint.emit b := by
  rw [winner,pick_eq (fits ok)]
  rfl

def bits (b : Books) := ((winner b).map Proposal.bits).getD []

theorem bits_eq {b : Books} (ok : CountsOK b) : bits b = bitsOf b := by
  rw [bits,winner_eq ok];rfl

def coder : Coder where
  encode := bits
  ok b count legal := by rw [bits_eq count];exact (certified count legal).1

theorem optimal {b : Books} (count : CountsOK b) (legal : Legal .complete b.literals b.distances)
    {other : Wire.Bits} (valid : HeaderSpec .complete b other) :
    (bits b).length ≤ other.length := by
  rw [bits_eq count]
  exact (certified count legal).2 _ valid

theorem raw_eq {h xs : Bytes} {ts : List LZ.Token} (valid : LZ.Expands limits h ts xs) :
    raw coder ts = raw Joint.coder ts := by
  rw [Describe.raw_eq _ valid,Describe.raw_eq _ valid]
  simp only [fields,coder,bits_eq (Training.counts ts),Joint.coder]

end RCompress.Deflate.Describe.Zeros
