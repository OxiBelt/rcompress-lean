import RCompress.Cost.AuxWork

namespace RCompress.Brotli.Run.Aux.Factor
open Deflate.Describe.Joint (Tariff Amount fees)

def rate (bs : List Piece) (a b : Nat) := tariff bs ⟨a,b⟩

variable {a b w k : Nat} {bs : List Piece} {t : Cells}

theorem isolate (bs : List Piece) (a b : Nat) (nonzero : w ≠ 0) (free : w ≠ 17) :
    rate bs a b w = rate bs a 0 w := by
  funext d
  have lock : (Grid.mk a b).lock w d = (Grid.mk a 0).lock w d := by
    simp [Grid.lock,beq_eq_false_iff_ne.mpr free]
  have direct : (Grid.mk a b).model w d w = (Grid.mk a 0).model w d w := by
    simp [Grid.model]
  have repeatEq : (Grid.mk a b).model w d (tag w) = (Grid.mk a 0).model w d (tag w) := by
    simp [tag,nonzero,Grid.model]
  simp only [rate,tariff,lock,samePrice direct repeatEq]

theorem isolate_many (bs : List Piece) (a b : Nat) (ws : List Nat)
    (independent : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ 17) :
    solveTable (rate bs a b) ws = solveTable (rate bs a 0) ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨⟨nz,free⟩,tail⟩ := List.forall_mem_cons.mp independent
    rw [solveTable,solveTable,isolate bs a b nz free,ih tail]

def singleRow (f : Nat → Amount) (d : Nat) (t : Cells) : Cells :=
  let price := f d
  Array.ofFn fun i : Fin 33 => tryWidth (fun _ => price) t i.val d

theorem only (f : Nat → Amount) (d : Nat) (t : Cells) (j : Nat)
    (low : d < 6) (forced : ∀ k, k ≠ d → f k = none) :
    advance f t j = tryWidth f t j d := by
  have without (k) (diff : k ≠ d) : tryWidth f t j k = none := by
    simp [tryWidth,forced k diff]
  have same (xs : List Nat) : xs.filterMap (tryWidth f t j) =
      (xs.filter (fun k => k == d)).filterMap (tryWidth f t j) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x = d
      · simp [h,List.filterMap_cons,ih]
      · simp [h,without x h,ih]
  have exactly : (List.range 6).filter (fun k => k == d) = [d] := by
    have all : (List.range 6).all (fun w => (List.range 6).filter (fun k => k == w) == [w]) = true :=
      by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp all d (List.mem_range.mpr low))
  rw [advance,same,exactly]
  cases e : tryWidth f t j d <;> simp [e]

theorem forcedRow (f : Nat → Amount) (d : Nat) (t : Cells)
    (low : d < 6) (forced : ∀ k, k ≠ d → f k = none) :
    singleRow f d t = makeRow f t := by
  unfold singleRow makeRow
  dsimp only
  congr 1
  funext i
  rw [reused,only _ _ _ _ low forced]
  rfl

theorem zeroRow (bs : List Piece) (a : Nat) (low : b < 6) (t : Cells) :
    singleRow (rate bs a b 17) b t = makeRow (rate bs a b 17) t := by
  apply forcedRow _ _ _ low
  intro k h
  simp [rate,tariff,Grid.lock,h]

theorem copyRow (bs : List Piece) (low : a < 6) (t : Cells) :
    singleRow (rate bs a 0 16) a t = makeRow (rate bs a 0 16) t := by
  apply forcedRow _ _ _ low
  intro k h
  simp [rate,tariff,Grid.lock,h]

end RCompress.Brotli.Run.Aux.Factor
