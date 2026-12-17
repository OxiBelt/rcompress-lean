import RCompress.Algorithms.Checkpoint.BoundaryKey

namespace RCompress.LZ.Checkpoint
open Credit

/-- Scatter into the shortest contiguous address space sufficient for
    both the current parse and the declared observation. -/
def rebuild (n r : Nat) (ts : List Token) (ys : Bytes) :=
  (scatter (addresses n r ts) ys (Array.replicate (span n r ts) 0)).toList.reverse

variable {p : Limits} {h x ys : Bytes} {ts : List Token} {n r : Nat}

theorem buildSize (n r : Nat) (ts : List Token) (ys : Bytes) :
    (rebuild n r ts ys).length = span n r ts := by simp [rebuild,scatter_size]

theorem recover (len : ys.length = (addresses n r ts).length) :
    key n r ts (rebuild n r ts ys) = ys := by
  rw [key,rebuild,List.reverse_reverse,Array.toArray_toList]
  exact identity (distinct ..) (fun _ m => by rw [Array.size_replicate];exact limit m) len

theorem minLive (ok : Expands p h ts x) (r : Nat) :
    min (span h.length r ts) (residual r ts) = live h.length r ts := by
  have := (possible.mp ⟨_,ok⟩).2.1
  unfold span live
  omega

theorem restore (ok : Expands p h ts x) (r : Nat) :
    observe p r (rebuild h.length r ts (key h.length r ts h)) ts =
      some (x,retain r (h++x)) := by
  have same := (classified (g := rebuild h.length r ts (key h.length r ts h)) ok r
    (by rw [buildSize];exact Nat.le_refl _) (by rw [buildSize,minLive ok])).mp
      (recover (keySize ..)).symm
  rw [← same,observe,decode_iff.mpr ok];rfl

theorem restoreExactly (ok : Expands p h ts x) (len : ys.length = (addresses h.length r ts).length) :
    observe p r (rebuild h.length r ts ys) ts = observe p r h ts ↔ ys = key h.length r ts h := by
  rw [eq_comm,← classified ok r (by rw [buildSize];exact Nat.le_refl _)
    (by rw [buildSize,minLive ok]),recover len,eq_comm]

end RCompress.LZ.Checkpoint
