import RCompress.Formats.Deflate.Learned.DistanceHole

namespace RCompress.Deflate.Learned
open RCompress.Deflate.Dynamic

def hole (b : Books) :=
  let seen := rates b
  ((List.range' 1 6).find? (fun v => !seen.contains v)).getD 0

def index (gap p : Nat) := if p < gap then p-1 else p-2

def restore (gap i : Nat) := if i+1 < gap then i+1 else i+2

theorem skipped (b : Books) : 1 ≤ hole b ∧ hole b ≤ 6 ∧ ¬Has b (hole b) := by
  rw [hole]
  cases h : (List.range' 1 6).find? (fun v => !(rates b).contains v) with
  | none =>
    obtain ⟨m,hit,no⟩ := missing b
    have := List.find?_eq_none.mp h _ hit
    simp [occurs,no] at this
  | some k =>
    have ⟨i,small,eq⟩ := List.mem_range'.mp (List.mem_of_find?_eq_some h)
    have gap := List.find?_some h
    simp [occurs] at gap
    exact ⟨by dsimp;omega,by dsimp;omega,gap⟩

variable {b : Books} {p q : Nat}

theorem inside (hit : Has b p) : 1 ≤ p ∧ p ≤ 28 ∧ p ≠ hole b := by
  have ne : p ≠ hole b := by intro eq;exact (skipped b).2.2 (eq ▸ hit)
  obtain ⟨i,ok,rfl⟩ := hit
  exact ⟨(bounds ok).1,(bounds ok).2,ne⟩

theorem rank (hit : Has b p) :
    index (hole b) p < 27 ∧ restore (hole b) (index (hole b) p) = p := by
  have hp := inside hit
  have gap := skipped b
  unfold restore index
  repeat' first | omega | split

theorem compare (x : Has b p) (y : Has b q) :
    index (hole b) p ≤ index (hole b) q ↔ p ≤ q := by
  have hp := inside x
  have hq := inside y
  have gap := skipped b
  unfold index
  repeat' first | omega | split

theorem equal (x : Has b p) (y : Has b q) :
    index (hole b) p = index (hole b) q ↔ p = q := by
  rw [Nat.eq_iff_le_and_ge,compare x y,compare y x]
  exact Nat.eq_iff_le_and_ge.symm

end RCompress.Deflate.Learned
