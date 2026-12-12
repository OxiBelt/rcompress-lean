import RCompress.Algorithms.Periodic

namespace RCompress.LZ

/-- A shared append-only workspace. The index is recomputed after each
    push, so overlap reads already committed bytes. -/
abbrev Buffer := Array UInt8

def appendCopy (h : Buffer) (d : Nat) : Nat → Buffer
  | 0 => h
  | n+1 =>
    let x := h[h.size-d]?.getD 0
    appendCopy (h.push x) d n

theorem appendCopy_size (h : Buffer) (d n : Nat) :
    (appendCopy h d n).size = h.size+n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => rw [appendCopy,ih,Array.size_push]; omega

theorem appendCopy_list (h : Buffer) (d n : Nat) :
    (appendCopy h d n).toList = h.toList ++ scalar h.toList d n := by
  induction n generalizing h with
  | zero => simp [appendCopy,scalar]
  | succ n ih =>
    rw [appendCopy,ih,scalar,Array.toList_push]
    simp [Array.getElem?_toList]

theorem appendCopy_periodic (h : Bytes) {d : Nat} (pos : 0 < d) (avail : d ≤ h.length) (n : Nat) :
    appendCopy h.toArray d n = (h ++ periodic h d n).toArray := by
  rw [periodic_eq_scalar pos avail,← Array.toList_inj,appendCopy_list]

/-- A source-read event count, with constant-cost indexing assumed. -/
def indexEvents (d n : Nat) (h : Buffer) : Nat :=
  match n with
  | 0 => 0
  | m+1 => 1 + indexEvents d m (h.push (h[h.size-d]?.getD 0))

theorem index_exact (d n : Nat) (h : Buffer) : indexEvents d n h = n := by
  induction n generalizing h <;> simp [indexEvents, *, Nat.add_comm]

end RCompress.LZ
