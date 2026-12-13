import RCompress.Prefix.Sparse

namespace RCompress.PrefixCode

def bump (a : Array Nat) (s : Nat) := a.modify s (· + 1)

def histogram (n : Nat) (events : List Nat) :=
  (events.foldl bump (Array.replicate n 0)).toList

def bill (widths events : List Nat) := (events.map (width widths)).sum

variable {n i : Nat} {a : Array Nat} {events ls : List Nat}

@[simp] theorem bumps_size (a : Array Nat) (xs : List Nat) :
    (xs.foldl bump a).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons s xs ih => rw [List.foldl_cons,ih,bump,Array.size_modify]

@[simp] theorem histogram_size (n : Nat) (events : List Nat) :
    (histogram n events).length = n := by simp [histogram]

theorem bumps_count (events : List Nat) (live : i < a.size) :
    width (events.foldl bump a).toList i = width a.toList i + events.count i := by
  induction events generalizing a with
  | nil => simp
  | cons s xs ih =>
    have next : i < (bump a s).size := by simpa [bump]
    rw [List.foldl_cons,ih next,List.count_cons]
    by_cases eq : s = i
    · subst s
      simp [width,bump,Array.getElem?_eq_getElem live]
      omega
    · simp [width,bump,eq]

theorem frequency (events : List Nat) (live : i < n) :
    width (histogram n events) i = events.count i := by
  rw [histogram,bumps_count _ (by simpa : i < (Array.replicate n 0).size)]
  simp [width,live]

theorem occurrence :
    0 < width (histogram n events) i ↔ i < n ∧ i ∈ events := by
  by_cases live : i < n
  · rw [frequency _ live,List.count_pos_iff]
    simp [live]
  · exact iff_of_false (fun positive => live (by simpa using width_pos positive))
      (fun h => live h.1)

theorem increment (ws ls : List Nat) (live : i < ws.length) :
    PM.pathCost (ws.modify i (· + 1)) ls = PM.pathCost ws ls + width ls i := by
  induction ws generalizing i ls with
  | nil => contradiction
  | cons x xs ih =>
    cases ls with
    | nil => simp [PM.pathCost,width]
    | cons k ks =>
      cases i with
      | zero => simp [List.modify_cons,PM.pathCost,width,Nat.add_mul];omega
      | succ i =>
        rw [List.modify_succ_cons,PM.path_cons,PM.path_cons,ih ks (Nat.lt_of_succ_lt_succ live)]
        simp [width,Nat.add_assoc]

theorem bumps_price (ls : List Nat) (fit : ∀ s ∈ events, s < a.size) :
    PM.pathCost (events.foldl bump a).toList ls = PM.pathCost a.toList ls + bill ls events := by
  induction events generalizing a with
  | nil => simp [bill]
  | cons s xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp fit
    have next : ∀ t ∈ xs, t < (bump a s).size := by simpa [bump]
    rw [List.foldl_cons,ih next,bump,Array.toList_modify,increment _ _ (by simpa)]
    simp [bill,Nat.add_assoc]

theorem histogram_price (ls : List Nat) (fit : ∀ s ∈ events, s < n) :
    PM.pathCost (histogram n events) ls = bill ls events := by
  have none (k : Nat) (ys : List Nat) : PM.pathCost (List.replicate k 0) ys = 0 := by
    induction k generalizing ys with
    | zero => simp [PM.pathCost]
    | succ k ih =>
      cases ys with
      | nil => simp [PM.pathCost]
      | cons x xs => rw [List.replicate_succ,PM.path_cons,ih];simp
  rw [histogram,bumps_price _ (by simpa : ∀ s ∈ events, s < (Array.replicate n 0).size)]
  simp [none]

def learned (depth n : Nat) (events : List Nat) := PM.sparse (histogram n events) depth

theorem optimal {depth : Nat} (positive : 0 < depth) (room : n ≤ 2^depth)
    (fit : ∀ s ∈ events, s < n) (ok : Fits ls depth) (allowed : ∀ s ∈ events, 0 < width ls s) :
    bill (learned depth n events) events ≤ bill ls events := by
  have cap : (PM.active (histogram n events)).length ≤ 2^depth := by
    have := PM.active_bound (histogram n events)
    rw [histogram_size] at this;exact Nat.le_trans this room
  rw [← histogram_price _ fit,← histogram_price ls fit]
  exact PM.sparse_min positive cap ok (fun s h => allowed _ (occurrence.mp h).2)

end RCompress.PrefixCode
