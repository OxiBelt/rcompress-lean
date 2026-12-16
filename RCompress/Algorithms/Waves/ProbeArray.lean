import RCompress.Algorithms.Waves.ProbeAddress

namespace RCompress.LZ.Wave.Joint.Probe.Normal.DP
variable {n : Nat}
abbrev Grid (n : Nat) := Array (List (Entry n))

def load (a : Grid n) (i : Nat) := a[i]?.getD []

def compute (xs : List (Input n)) (m : Nat) (a : Grid n) :=
  let qs := subset n m
  if qs.isEmpty then origin n
  else merge (pending xs qs).length qs (fun j => load a (clear m j))

def fill (xs : List (Input n)) : Nat → Grid n
  | 0 => #[]
  | m+1 =>
    let prev := fill xs m
    prev.push (compute xs m prev)

def fast (xs : List (Input n)) := load (fill xs (2^n)) (2^n-1)

theorem size (xs : List (Input n)) (m : Nat) : (fill xs m).size = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [fill,Array.size_push,ih]

theorem present_at (xs : List (Input n)) {m i : Nat} (before : i < m) :
    load (fill xs m) i = compute xs i (fill xs i) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [load,fill,Array.getElem?_push,size]
    split
    next last => subst i;rfl
    next => exact ih (by omega)

theorem entry (xs : List (Input n)) (m : Nat) :
    Solved (pending xs (subset n m)) (subset n m) (compute xs m (fill xs m)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [compute]
    split
    next trivial =>
      rw [List.isEmpty_iff.mp trivial]
      exact base _
    next yes =>
      refine step (fun eq => yes (List.isEmpty_iff.mpr eq)) ?_
      intro j hit
      obtain ⟨small,remove⟩ := earlier hit
      have no : j ≠ none := by
        rintro rfl
        exact header n (List.mem_filter.mp hit).1
      have nd : (subset n m).Nodup := (distinct n).filter _
      rw [← erase xs nd no,← remove,present_at xs small]
      exact ih _ small

theorem outcome (xs : List (Input n)) : Solved xs (edges n) (fast xs) := by
  have h := entry xs (2^n-1)
  rw [top,initial] at h
  rw [fast,present_at xs (by have := Nat.two_pow_pos n;omega)]
  exact h

theorem live_bounds (xs : List (Input n)) {m i : Nat} (before : i < m) :
    (load (fill xs m) i).length ≤ n+1 := by
  rw [present_at xs before]
  have le : (subset n i).length ≤ n := by
    simpa [edges,subset] using List.length_filter_le (bits n i) (edges n)
  exact Nat.le_trans (cap (entry xs i)) (Nat.succ_le_succ le)

end RCompress.LZ.Wave.Joint.Probe.Normal.DP
