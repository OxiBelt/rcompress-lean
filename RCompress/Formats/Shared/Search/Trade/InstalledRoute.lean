import RCompress.Formats.Shared.Search.Trade.FrozenEntry

namespace RCompress.Shared.Search.Trade
open Brotli Share

namespace Frozen
open Length

/-- Keep the planning result as data. No policy computation occurs
    when interpreting the selected entries for a target. -/
structure RowPlan where
  capacity : Nat
  billed : Bill
  entries : List Entry

def RowPlan.shelf (r : RowPlan) : Shelf := ⟨r.capacity,evaluate r.entries⟩

@[noinline] def fromPoint (d : Dictionary) (n : Nat) (js : List Job) (pt : Point) : RowPlan :=
  ⟨d.capacity n,pt.bill,install (band d n) n js (restore pt)⟩

def build (xs : List Bytes) (limit : Nat) (score : Bill → Nat) (n : Nat) (d : Dictionary) :=
  let b := band d n
  if b.size = 0 then RowPlan.mk (d.capacity n) .zero []
  else
    let js := jobs d.transforms
    let pt := (chooseAt b.size n xs js limit score).get (canBuy ..)
    fromPoint d n js pt

theorem shelfEq (xs : List Bytes) (limit : Nat) (score : Bill → Nat)
    (n : Nat) (d : Dictionary) :
    (build xs limit score n d).shelf = atBase (select xs limit score) n d := by
  rw [build,atBase]
  dsimp only
  split
  · rfl
  next =>
    rw [fromPoint,RowPlan.shelf]
    congr 1
    funext out
    exact exactQuery ..

theorem reserved (xs : List Bytes) (limit : Nat) (score : Bill → Nat)
    (order : respects score) (n : Nat) (d : Dictionary) :
    (build xs limit score n d).billed.bits ≤ limit := by
  rw [build]
  dsimp only
  split
  · exact Nat.zero_le _
  · exact (selectOptimal _ _ _ _ _ _ (uniqueJobs _) order).2.1

theorem entryCount (xs : List Bytes) (limit : Nat) (score : Bill → Nat)
    (n : Nat) (d : Dictionary) :
    (build xs limit score n d).entries.length =
    if (band d n).size = 0 then 0 else (jobs d.transforms).length := by
  rw [build]
  dsimp only
  split
  · rfl
  next =>
    simp only [fromPoint]
    generalize (chooseAt ..).get _ = pt
    have h := installed (band d n) n (jobs d.transforms) (restore pt)
    exact (List.length_map ..).symm.trans ((congrArg List.length h).trans (lengthPlan ..))

end Frozen

end RCompress.Shared.Search.Trade
