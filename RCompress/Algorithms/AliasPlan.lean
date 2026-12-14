import RCompress.Formats.Deflate.AliasMenu

namespace RCompress.Deflate.Variant.Repair
open Wire

def finish (pos : Nat) (ps : List Splice.Piece) := pos+(Splice.encode pos ps).length

def select (r : Record) (pos : Nat) :=
  (options r).minOn (fun a => a.span pos) (by simp [options])

def solve (i : Nat) : List Record → List Splice.Piece
  | [] => []
  | r::rs =>
    let p := select r i
    p::solve (i+p.span i) rs

theorem monotone {i j : Nat} (le : i ≤ j) (p : Splice.Piece) :
    i+p.span i ≤ j+p.span j := by
  cases p <;> simp only [Splice.Piece.span,padding] <;> omega

theorem advance (pos : Nat) (p : Splice.Piece) (ps : List Splice.Piece) :
    finish pos (p::ps) = finish (pos+p.span pos) ps := by
  simp only [finish,Splice.encode,List.length_append,Splice.Piece.size,Nat.add_assoc]

theorem picked (r : Record) (i : Nat) : select r i ∈ options r := List.minOn_mem

theorem least {i : Nat} {r : Record} {p : Splice.Piece} (member : p ∈ options r) :
    (select r i).span i ≤ p.span i := List.apply_minOn_le_of_mem member

theorem path (rs : List Record) (i : Nat) : From rs (solve i rs) := by
  induction rs generalizing i with
  | nil => exact .nil
  | cons r rs ih => exact .step (picked ..) (ih _)

theorem best_end {rs : List Record} {ps : List Splice.Piece} {i j : Nat}
    (le : i ≤ j) (input : From rs ps) :
    finish i (solve i rs) ≤ finish j ps := by
  induction input generalizing i j with
  | nil => exact le
  | @step r p rs ps mem _ ih =>
    have next : i+(select r i).span i ≤ j+p.span j :=
      Nat.le_trans (Nat.add_le_add_left (least mem) _) (monotone le _)
    rw [solve]
    rw [advance,advance]
    exact ih next

end RCompress.Deflate.Variant.Repair
