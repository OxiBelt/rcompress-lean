import RCompress.Algorithms.StopGraph

namespace RCompress.LZ.HashIndex

variable {a : Buffer} {n i : Nat}

/-- Three-byte lookahead is only relevant at positions with room
    for a match. At such positions, the full prefix hash is unchanged. -/
theorem at_cut (slots : Nat) (le : n ≤ a.size) (room : i+3 ≤ n) :
    hash slots (a.extract 0 n) i = hash slots a i := by
  have same (k : Nat) (lt : k < n) : (a.extract 0 n)[k]? = a[k]? := by
    rw [Array.getElem?_extract_of_lt (by omega),Array.getElem?_eq_getElem (by omega)]
    simp
  rw [hash,hash,same i (by omega),same (i+1) (by omega),same (i+2) (by omega)]

theorem row_cut (slots : Nat) (le : n ≤ a.size) (room : i+3 ≤ n) :
    row (build slots (a.extract 0 n)) i = row (build slots a) i := by
  have length : (a.extract 0 n).size = n := by simp [le]
  rw [(correct ..).2 _ (by omega),(correct ..).2 _ (by omega),at_cut slots le room]
  apply List.filter_congr
  intro j inside
  have := List.mem_range.mp (List.mem_reverse.mp inside)
  rw [at_cut slots le (show j+3 ≤ n by omega)]

end RCompress.LZ.HashIndex

namespace RCompress.LZ.Graph

variable {a : Buffer} {p : Limits} {n slots depth i : Nat} {t : Token} {ts : List Token}

theorem prefix_edge (min : 3 ≤ p.minLength) (le : n ≤ a.size) :
    ((indexed p a slots depth).stopAt n).Allowed i t ↔
      (indexed p (a.extract 0 n) slots depth).Allowed i t := by
  cases t with
  | lit => simp [Allowed,indexed,stopAt]
  | copy d k =>
    apply and_congr_right
    intro edge
    have valid : Edge p (a.extract 0 n) i (.copy d k) := edge
    have range := edge_copy.mp valid
    have := range.1.2.2.1
    have := range.2.2.2.1
    have size : (a.extract 0 n).size = n := by simp [le]
    change i-d ∈ (HashIndex.row (HashIndex.build slots a) i).take depth ↔
      i-d ∈ (HashIndex.row (HashIndex.build slots (a.extract 0 n)) i).take depth
    rw [HashIndex.row_cut slots le (by omega)]

theorem prefix_route (min : 3 ≤ p.minLength) (le : n ≤ a.size) :
    ((indexed p a slots depth).stopAt n).Route i ts ↔
      (indexed p (a.extract 0 n) slots depth).Route i ts := by
  induction ts generalizing i with
  | nil => simp [Route,indexed,stopAt]
  | cons t ts ih => rw [Route,Route,prefix_edge min le,ih]

theorem full_stop (min : 3 ≤ p.minLength) (le : n ≤ a.size) (wide : p.window ≤ depth) :
    ((indexed p a slots depth).stopAt n).Route i ts ↔
      Expands p (before a i) ts ((remaining a i).take (n-i)) := by
  rw [prefix_route min le,complete_iff min wide]
  by_cases live : i ≤ n
  · change Parse p ((indexed p a slots depth).stopAt n).input _ _ ↔ _
    rw [Parse,before_at _ live,remaining_at]
    rfl
  have len : (a.extract 0 n).size = n := by simp [le]
  have eq : remaining (a.extract 0 n) i = [] := by
    rw [List.eq_nil_iff_length_eq_zero,remaining_length,len];omega
  simp only [Parse,eq,show n-i = 0 by omega,List.take_zero]
  cases ts with
  | nil => simp
  | cons t ts =>
    have none (h : Bytes) : ¬Expands p h (t::ts) [] := by
      intro run;have := run.progress;simp at this
    simp [none]

end RCompress.LZ.Graph
