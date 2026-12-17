import RCompress.Algorithms.Reservation.JumpedCursor

namespace RCompress.LZ.Reservation.Compact

def distance (w cursor index : Nat) :=
  if index < cursor then cursor-index else cursor+w-index

theorem inverse {w cursor index : Nat} (ok : cursor < max 1 w) (le : index < w) :
    let d := distance w cursor index
    0 < d ∧ d ≤ w ∧ Ring.loc w cursor d = index := by
  simp only [distance,Ring.loc]
  repeat' first | omega | split

theorem physical {s t : Ring} {w : Nat} {xs : Bytes}
    (a : s.Holds w xs) (b : t.Holds w xs) (full : w ≤ xs.length)
    (same : s.cursor = t.cursor) : s.cells = t.cells := by
  apply Array.ext (a.capacity.trans b.capacity.symm)
  intro i hi hj
  have valid : i < w := by rwa [← a.capacity]
  have ⟨pos,bound,addr⟩ := inverse a.cursor valid
  have l := a.lookup _ pos (by rw [a.used,Nat.min_eq_left full];exact bound)
  have r := b.lookup _ pos (by rw [b.used,Nat.min_eq_left full];exact bound)
  have eq := l.trans r.symm
  rw [Ring.read,Ring.read,a.capacity,b.capacity,← same,addr,
    Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hj] at eq
  exact eq

end RCompress.LZ.Reservation.Compact
