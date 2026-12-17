import RCompress.Formats.Brotli.Transforms

namespace RCompress.Shared.Search
open Brotli

/-- The two affixes must consume disjoint parts of the target.
    An empty core is an ordinary successful return. -/
def peel (a b out : Bytes) : Option Bytes :=
  if a.length+b.length ≤ out.length then
    if out.take a.length = a then
      let tail := out.drop a.length
      let n := tail.length-b.length
      if tail.drop n = b then some (tail.take n) else none
    else none
  else none

theorem peel_iff {a b out core : Bytes} : peel a b out = some core ↔ out = a++core++b := by
  constructor
  · intro yes
    simp only [peel] at yes
    split at yes <;> try contradiction
    split at yes <;> try contradiction
    next eq =>
      split at yes <;> try contradiction
      next last =>
        cases yes
        let tail := out.drop a.length
        let n := tail.length-b.length
        have splitTail := List.take_append_drop n tail
        change tail.drop n = b at last
        rw [last] at splitTail
        rw [List.append_assoc,splitTail,← eq]
        exact (List.take_append_drop ..).symm
  · rintro rfl
    simp [peel,List.append_assoc]

theorem lengths {a b out core : Bytes} (h : peel a b out = some core) :
    out.length = a.length+core.length+b.length := by simp [peel_iff.mp h,Nat.add_assoc]

theorem overlap {a b out : Bytes} (h : out.length < a.length+b.length) :
    peel a b out = none := by simp [peel,Nat.not_le_of_gt h]

theorem counter : ([1] : Bytes).take 1 = [1] ∧ ([1] : Bytes).drop 0 = [1] ∧
    peel [1] [1] [1] = none ∧ peel [1] [1] [1,1] = some [] := by decide +kernel

end RCompress.Shared.Search
