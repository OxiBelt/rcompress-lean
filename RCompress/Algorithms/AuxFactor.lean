import RCompress.Algorithms.AuxOverlay

namespace RCompress.Brotli.Run.Aux.Factor
open Deflate.Describe.Joint (Tariff Amount fees)

/-- Everything to the right of tag 17 is independent of its price. -/
def right (bs : List Piece) (a : Nat) : Cells :=
  let R := rate bs a 0
  let high := solveTable R (clOrder.drop 9)
  makeRow (R 6) (singleRow (R 16) a high)

def middle (bs : List Piece) (a : Nat) (base : Cells) (five : Array Amount) (b : Nat) :=
  let R := rate bs a b
  let fixed := singleRow (R 17) b base
  let next := Array.ofFn fun i : Fin 33 => advance (read five) fixed i.val
  makeRow (R 0) next

def center (bs : List Piece) (a : Nat) : Cells :=
  let base := right bs a
  let five := memo (rate bs a 0 5)
  folded (middle bs a base five)

def layers (bs : List Piece) (a : Nat) (s : Nat) :=
  let R := rate bs a 0
  let b3 := makeRow (R 4) (center bs a)
  let b2 := makeRow (R 3) b3
  if s = 3 then b3 else if s = 2 then b2 else makeRow (R 1) (makeRow (R 2) b2)

def boards (bs : List Piece) (a : Nat) : List (Nat × Cells) :=
  let R := rate bs a 0
  let b3 := makeRow (R 4) (center bs a)
  let b2 := makeRow (R 3) b3
  let b0 := makeRow (R 1) (makeRow (R 2) b2)
  [(0,b0),(2,b2),(3,b3)]

theorem shared (bs : List Piece) (a : Nat) :
    boards bs a = skips.map (fun s => (s,layers bs a s)) := by rfl

variable {bs : List Piece} {s a b : Nat}

theorem right_ok (bs : List Piece) (low : a < 6) (b : Nat) :
    right bs a = solveTable (rate bs a b) (clOrder.drop 7) := by
  rw [isolate_many bs a b (clOrder.drop 7) (by decide +kernel)]
  unfold right
  dsimp only
  rw [copyRow _ low]
  rfl

theorem center_ok (bs : List Piece) (low : a < 6) :
    Family (rate bs a) (clOrder.drop 4) (center bs a) := by
  unfold center
  rw [fold_eq]
  apply merged
  intro b small
  unfold middle
  dsimp only
  rw [zeroRow _ _ small,right_ok _ low b,
    ← isolate bs a b (w := 5) (by decide) (by decide)]
  exact solved _ _

theorem layers_ok (bs : List Piece) (low : a < 6) (hit : s ∈ skips) :
    Family (rate bs a) (clOrder.drop s) (layers bs a s) := by
  have m := center_ok bs low
  have b3 := prepend (w := 4) m (rate bs a 0 4) (fun b _ => isolate bs a b (by decide) (by decide))
  have b2 := prepend (w := 3) b3 (rate bs a 0 3) (fun b _ => isolate bs a b (by decide) (by decide))
  have b1 := prepend (w := 2) b2 (rate bs a 0 2) (fun b _ => isolate bs a b (by decide) (by decide))
  have b0 := prepend (w := 1) b1 (rate bs a 0 1) (fun b _ => isolate bs a b (by decide) (by decide))
  simp [skips] at hit
  rcases hit with rfl|rfl|rfl
  · exact b0
  · exact b2
  · exact b3

theorem head_ok (bs : List Piece) (a b : Nat) (hit : s ∈ skips) :
    fees (rate bs a b) (clOrder.take s) [] = fees (rate bs a 0) (clOrder.take s) [] := by
  have same (ws : List Nat) (free : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ 17) :
      fees (rate bs a b) ws [] = fees (rate bs a 0) ws [] := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      obtain ⟨⟨nz,live⟩,rest⟩ := List.forall_mem_cons.mp free
      simp only [fees,List.tail_nil,isolate bs a b nz live,ih rest]
  apply same
  simp [skips] at hit
  rcases hit with rfl|rfl|rfl <;> decide +kernel

end RCompress.Brotli.Run.Aux.Factor
