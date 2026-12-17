import RCompress.Algorithms.Reservation.CompactLoad

namespace RCompress.LZ.Reservation.Compact

/-- In a fixed, mutable cell array a write can change just its named
    index. Cursor and occupancy operations are outside this model. -/
def Covers (before after : Ring) (indices : List Nat) :=
  ∀ i, i ∉ indices → after.cells[i]? = before.cells[i]?

def touches (s : Ring) : Bytes → List Nat
  | [] => []
  | x::xs => s.cursor :: touches (s.put x) xs

theorem recorded (s : Ring) (xs : Bytes) :
    (touches s xs).length = xs.length ∧ Covers s (s.load xs) (touches s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨count,unchanged⟩ := ih (s.put x)
    refine ⟨by rw [touches,List.length_cons,List.length_cons,count],?_⟩
    intro i outside
    simp only [touches,List.mem_cons,not_or] at outside
    change ((s.put x).load xs).cells[i]? = _
    rw [unchanged i outside.2,Ring.put,Array.getElem?_setIfInBounds_ne (Ne.symm outside.1)]

def trace (s : Ring) (xs : Array UInt8) :=
  let n := xs.size-s.cells.size
  if n = 0 then touches s xs.toList
  else touches (jump s n) (xs.toList.drop n)

theorem bound (s : Ring) (xs : Array UInt8) :
    (trace s xs).length = min xs.size s.cells.size ∧ Covers s (Compact.load s xs) (trace s xs) := by
  dsimp only [trace,Compact.load]
  split
  next eq =>
    rw [← Array.foldl_toList]
    exact ⟨by rw [(recorded ..).1,Array.length_toList];omega,(recorded ..).2⟩
  next ne =>
    rw [startAt]
    refine ⟨by rw [(recorded ..).1,List.length_drop,Array.length_toList];omega,?_⟩
    exact (recorded ..).2

theorem original {w c d : Nat} (pos : 0 < d) (fit : d ≤ w) :
    distance w c (Ring.loc w c d) = d := by
  unfold distance Ring.loc
  repeat' first | omega | split

theorem necessary {n w : Nat} {r : Ring} {indices : List Nat}
    (ok : r.Holds w (List.replicate n 1))
    (writes : Covers (Ring.create w) r indices) :
    min n w ≤ indices.length := by
  let ids := indices.map (fun i => distance w r.cursor i - 1)
  have subset : List.range (min n w) ⊆ ids := by
    intro i entry
    have lt := List.mem_range.mp entry
    let j := Ring.loc w r.cursor (i+1)
    have inside : j < w := Ring.address (by have := ok.cursor;omega) (by omega) (by omega)
    have touched : j ∈ indices := by
      apply Decidable.byContradiction
      intro fresh
      have read := ok.lookup (i+1) (by omega) (by rw [ok.used,List.length_replicate];omega)
      rw [Ring.read,ok.capacity,writes j fresh,Ring.create,Array.getElem?_replicate,
        ite_eq_left inside,List.length_replicate,List.getElem?_replicate,
        ite_eq_left (by omega : n-(i+1) < n)] at read
      contradiction
    exact List.mem_map.mpr ⟨j,touched,by dsimp [j];rw [original (by omega) (by omega)];omega⟩
  have count := List.nodup_range.length_le_of_subset subset
  simpa only [ids,List.length_map,List.length_range] using count

theorem sharp (w n : Nat) {indices : List Nat}
    (writes : Covers (Ring.create w) (Compact.load (Ring.create w) (Array.replicate n 1)) indices) :
    min n w ≤ indices.length := by
  apply necessary _ writes
  rw [loadEq,← Array.foldl_toList,Array.toList_replicate]
  exact (Ring.initial w).load _

end RCompress.LZ.Reservation.Compact
