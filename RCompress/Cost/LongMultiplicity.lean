import RCompress.Algorithms.SparseEndpoints

namespace RCompress.Deflate.Describe.Number.Cache
open RCompress.Deflate.Dynamic (Books CountsOK)
open PrefixCode

def extra (r s d : Nat) (bs : List Batch) :=
  ((Joint.group bs 0).filter (fun b => second r s d b.size)).length

def data (bs : List Batch) := bs.flatMap Batch.expand

theorem total (r s d : Nat) (bs : List Batch) :
    139*extra r s d bs ≤ (data bs).length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [data,List.flatMap_cons,List.length_append,Batch.expand,List.length_replicate]
    simp only [extra,Joint.group,List.filter_cons,data] at ih ⊢
    split
    · rw [List.filter_cons]
      split
      next yes => have := (exception yes).1;rw [List.length_cons];omega
      next => omega
    next => omega

theorem preceding (r s d : Nat) (bs : List Batch) {i : Nat}
    (marked : 0 < width (data bs) i) (after : (data bs).length ≤ i+139) :
    139*extra r s d bs ≤ i := by
  induction bs generalizing i with
  | nil => simp [data,width] at marked
  | cons b bs ih =>
    have len : b.expand.length = b.size := List.length_replicate
    have shape : data (b::bs) = b.expand++data bs := rfl
    rw [shape,List.length_append,len] at after
    by_cases inside : i < b.expand.length
    · have nonzero : 0 < b.value := by
        rw [shape,width,List.getElem?_append_left inside,List.getElem?_eq_getElem inside,
          Option.getD_some] at marked
        rwa [List.eq_of_mem_replicate (List.getElem_mem inside)] at marked
      have small := total r s d bs
      have stay : extra r s d (b::bs) = extra r s d bs := by
        simp [extra,Joint.group,Nat.ne_of_gt nonzero]
      rw [stay]
      omega
    · have later : 0 < width (data bs) (i-b.size) := by
        rw [shape,width,List.getElem?_append_right (by omega : b.expand.length ≤ i),
          len] at marked
        exact marked
      specialize ih later (by omega)
      simp only [extra,Joint.group,List.filter_cons] at ih ⊢
      split
      · rw [List.filter_cons]
        split
        next yes => have := (exception yes).1;rw [List.length_cons];omega
        next => omega
      next => omega

theorem single {b : Books} (count : CountsOK b)
    (legal : Dynamic.Legal .complete b.literals b.distances) (r s d : Nat) :
    extra r s d (batches (Joint.input b)) ≤ 1 := by
  have same : data (batches (Joint.input b)) = Joint.input b := decode_batches _
  have start : 0 < width (data (batches (Joint.input b))) 256 := by
    rw [same,Joint.input,width,List.getElem?_append_left (by have := count.1;omega)]
    exact legal.1
  have le := preceding r s d _ start (by rw [same];have := Joint.total_widths count;omega)
  omega

end RCompress.Deflate.Describe.Number.Cache
