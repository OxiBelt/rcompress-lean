import RCompress.Formats.Brotli.Snapshots.StandaloneMinimum
import RCompress.Core.NarrowValues

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

def rank (order xs : List Nat) := xs.map order.idxOf
def width (order xs : List Nat) := Narrow.width (rank order xs)

variable {n k : Nat} {order xs : List Nat}

theorem distinct (perm : order.Perm (List.range n)) : order.Nodup :=
  perm.nodup_iff.mpr List.nodup_range

theorem inside (perm : order.Perm (List.range n)) (allowed : xs ⊆ List.range n)
    (x : Nat) (hit : x ∈ xs) : x ∈ order := perm.mem_iff.mpr (allowed hit)

theorem rank_lt {x : Nat} (ok : order.Nodup) (h : x ∈ order) (k : Nat) :
    order.idxOf x < k ↔ x ∈ order.take k := by
  constructor
  · intro lo
    have fit : order.idxOf x < (order.take k).length := by
      rw [List.length_take]
      have := List.idxOf_lt_length_of_mem h
      omega
    exact List.mem_iff_getElem.mpr ⟨_,fit,by rw [List.getElem_take,List.getElem_idxOf]⟩
  · intro mem
    obtain ⟨i,lt,eq⟩ := List.mem_iff_getElem.mp mem
    have pos : i < order.length := by rw [List.length_take] at lt;omega
    rw [List.getElem_take] at eq
    rw [←eq,ok.idxOf_getElem i pos]
    rw [List.length_take] at lt
    omega

theorem threshold (perm : order.Perm (List.range n)) (allowed : xs ⊆ List.range n) (d : Nat) :
    width order xs ≤ d ↔ xs ⊆ order.take (2^d) := by
  rw [width,rank,Narrow.minimum,List.forall_mem_map]
  exact ⟨fun low x h => (rank_lt (distinct perm) (inside perm allowed x h) _).mp (low x h),
    fun sub x h => (rank_lt (distinct perm) (inside perm allowed x h) _).mpr (sub h)⟩

theorem enough (perm : order.Perm (List.range n)) (allowed : xs ⊆ List.range n) :
    width order xs ≤ bits n := by
  have le := (Snapshots.width n (bits n)).mp (Nat.le_refl _)
  have len : order.length = n := by simpa using perm.length_eq
  rw [threshold perm allowed,List.take_of_length_le (by omega)]
  exact fun x h => inside perm allowed x h

end Pages

end RCompress.Brotli.Snapshots.OrderDP
