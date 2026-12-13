import RCompress.Algorithms.AuxFamily

namespace RCompress.Brotli.Run.Aux.Factor

def overlay (best next : Cells) : Cells :=
  Array.ofFn fun i : Fin 33 =>
    Option.merge (minOn Choice.price) (cell next i.val) (cell best i.val)

/-- Fold the later alternatives before constructing the next price
    branch. Keep the first price on ties to preserve the chosen book. -/
def collect (T : Nat → Cells) : List Nat → Cells
  | [] => Array.replicate 33 none
  | b::bs =>
    let prior := collect T bs
    overlay prior (T b)

theorem overlay_read (best next : Cells) (j : Nat) (small : j ≤ 32) :
    cell (overlay best next) j =
      Option.merge (minOn Choice.price) (cell next j) (cell best j) := by
  have le := Nat.lt_succ_of_le small
  simp [cell,overlay,le]

theorem collect_read (T : Nat → Cells) (bs : List Nat) (j : Nat) (small : j ≤ 32) :
    cell (collect T bs) j = (bs.filterMap fun b => cell (T b) j).minOn? Choice.price := by
  induction bs with
  | nil =>
    have le := Nat.lt_succ_of_le small
    simp [collect,cell,le]
  | cons b bs ih =>
    rw [collect,overlay_read _ _ _ small,ih,List.filterMap_cons]
    cases cell (T b) j with
    | none =>
      dsimp only
      cases (bs.filterMap (fun b => cell (T b) j)).minOn? Choice.price <;> rfl
    | some x =>
      dsimp only
      rw [List.minOn?_cons]
      cases (bs.filterMap (fun b => cell (T b) j)).minOn? Choice.price <;> rfl

def folded (T : Nat → Cells) := collect T (List.range 6)

theorem fold_eq (T : Nat → Cells) : folded T = merge T := by
  have len : (folded T).size = 33 := by
    change (collect T (0::[1,2,3,4,5])).size = _
    rw [collect];simp [overlay]
  apply Array.ext
  · simp [merge,len]
  intro i low high
  have small : i ≤ 32 := by omega
  have eq : cell (folded T) i = cell (merge T) i := by
    rw [folded,collect_read _ _ _ small,pool_eq _ small];rfl
  simpa [cell,Array.getElem?_eq_getElem low,Array.getElem?_eq_getElem high] using eq

end RCompress.Brotli.Run.Aux.Factor
