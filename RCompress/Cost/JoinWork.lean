import RCompress.Cost.JoinCap

namespace RCompress.Deflate.Splice.Align

theorem count {α : Type} (xs : List α) (g f : α → Nat) (b : Nat)
    (le : ∀ x, f x ≤ g x*b) : (xs.map f).sum ≤ (xs.map g).sum*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (le x) ih

theorem perRow (xs : List Chunk) (r : Phase) :
    (solve (xs.map prepare))[r.val].length ≤ width xs.length := by
  have h := capacity xs r.val
  simpa only [routes,residue,Nat.mod_eq_of_lt r.isLt] using h

theorem proposals (xs : List Chunk) (p : Phase) (x : Feature) :
    (children (solve (xs.map prepare)) x p).length ≤ (menu p.val).length * width xs.length := by
  rw [children,List.length_flatMap]
  generalize menu p.val = as
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (width xs.length)]
    exact Nat.add_le_add (by rw [offer,List.length_map];exact perRow xs _) ih

theorem lengthBound (xs : List Quote) : (trim xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.length_cons,trim,List.foldr_cons,← trim,putOne]
    split
    next => omega
    next =>
      rw [List.length_cons]
      exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le ..) ih)

/-- Charge a full membership pass and a full elimination pass
    at each insertion. Either pass may actually be shorter. -/
def comparisons : List Quote → Nat
  | [] => 0
  | _::xs => 2*(trim xs).length + comparisons xs

theorem tests (xs : List Quote) : comparisons xs ≤ xs.length*xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [comparisons,List.length_cons,Nat.mul_succ (xs.length+1) xs.length,Nat.succ_mul xs.length xs.length]
    have := lengthBound xs
    omega

def stages (rows : Rows) (x : Feature) (f : List Quote → Nat) :=
  ((List.finRange 8).map (fun p => f (children rows x p))).sum

theorem workAt (xs : List Chunk) (x : Feature) :
    let w := width xs.length
    stages (solve (xs.map prepare)) x List.length ≤ 17*w ∧
    stages (solve (xs.map prepare)) x comparisons ≤ 39*(w*w) := by
  intro w
  let g (p : Phase) := (menu p.val).length
  have size : ((List.finRange 8).map g).sum = 17 := by unfold g;decide +kernel
  have sq : ((List.finRange 8).map (fun i => g i * g i)).sum = 39 := by unfold g;decide +kernel
  rw [← size,← sq]
  constructor
  · exact count _ _ _ _ fun p => proposals xs p x
  · apply count
    intro p
    have le := proposals xs p x
    exact Nat.le_trans (tests _) (by rw [Nat.mul_mul_mul_comm];exact Nat.mul_le_mul le le)

end RCompress.Deflate.Splice.Align
