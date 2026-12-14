import RCompress.Cost.StartLedger
import RCompress.Formats.Deflate.Trained

namespace RCompress.Deflate.Describe.Obligation
open RCompress.Deflate.Dynamic PrefixCode

def minimum (ys : List Nat) := bill (learned 7 16 ys) ys
def extent (ys : List Nat) := Training.lastUsed 4 (ys.map permutation.idxOf)

variable {m : Metadata} {xs : List Nat} {rs : List Run}

theorem alphabet (path : Plan (prices m) none xs rs) :
    minimum (starts none xs) ≤ paid (prices m) (starts none xs) :=
  PrefixCode.optimal (by decide) (by decide) (fun _ mem => (live path _ mem).1)
    m.safe (fun _ mem => (live path _ mem).2)

theorem position {i : Nat} (small : i < 16) (active : 0 < prices m i) :
    permutation.idxOf i < m.fields.length := by
  rw [prices,width,scatter,List.getElem?_map,List.getElem?_range (by omega),Option.map_some,
    Option.getD_some] at active
  by_cases ok : permutation.idxOf i < m.fields.length
  · exact ok
  · rw [List.getElem?_eq_none (by omega)] at active
    contradiction

theorem metadata {rule : Rule} (head : m.valid rule) (path : Plan (prices m) none xs rs) :
    extent (starts none xs) ≤ m.fields.length := by
  rw [extent,Training.extent_le,List.forall_mem_map]
  exact ⟨head.2.2.2.2.1,fun _ h => position (live path _ h).1 (live path _ h).2⟩

end RCompress.Deflate.Describe.Obligation
