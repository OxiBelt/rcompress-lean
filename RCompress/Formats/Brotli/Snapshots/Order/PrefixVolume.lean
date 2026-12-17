import RCompress.Formats.Brotli.Snapshots.Order.RankPrefix
import RCompress.Formats.Brotli.Snapshots.Order.OrdinalSet

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

def cardinal (n m : Nat) := (members n m).length

def contains (needed chosen : Nat) := needed &&& chosen == needed

theorem subsetKey (xs ys : List Nat) :
    contains (key xs) (key ys) ↔ xs ⊆ ys := by
  rw [contains,beq_iff_eq,covers]

theorem reassembled {n : Nat} {xs : List Nat} (nd : xs.Nodup)
    (sub : xs ⊆ List.range n) : (members n (key xs)).Perm xs := by
  rw [List.perm_ext_iff_of_nodup (unique ..) nd]
  intro i
  rw [present,bit]
  exact ⟨And.right,fun h => ⟨List.mem_range.mp (sub h),h⟩⟩

variable {n : Nat} {order : List Nat}

theorem rankSize (ok : order.Perm (List.range n)) {i : Nat} (h : i < n) :
    cardinal n (key (order.take (i+1))) = i+1 := by
  have len : order.length = n := by simpa using ok.length_eq
  have nd := (List.take_sublist (i+1) order).nodup (distinct ok)
  have sub : order.take (i+1) ⊆ List.range n :=
    fun _ hit => ok.mem_iff.mp (List.mem_of_mem_take hit)
  rw [cardinal,(reassembled nd sub).length_eq,List.length_take,len]
  omega

theorem marked {xs : List Nat} (ok : order.Perm (List.range n)) (sub : xs ⊆ List.range n)
    (d : Nat) : contains (key xs) (key (order.take (2^d))) ↔ width order xs ≤ d := by
  rw [subsetKey,threshold ok sub]

theorem power {n d : Nat} : d < bits n ↔ 2^d < n := by
  have := Snapshots.width n d
  omega

end Pages

end RCompress.Brotli.Snapshots.OrderDP
