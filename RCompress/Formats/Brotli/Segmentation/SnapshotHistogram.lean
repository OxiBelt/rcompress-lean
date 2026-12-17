import RCompress.Formats.Brotli.Segmentation.SnapshotDeltas

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

namespace Bank

def mark (w : WordList) (a : Array Nat) (r : Request) :=
  if legal w r then a.modify r.2 Nat.succ else a

def tally (w : WordList) (a : Array Nat) (qs : List Request) :=
  qs.foldl (mark w) a

def histogram (w : WordList) (k : Nat) (qs : List Request) :=
  tally w (Array.replicate k 0) qs

theorem size (w : WordList) (a : Array Nat) (qs : List Request) :
    (tally w a qs).size = a.size := by
  induction qs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [show tally w a (x::xs) = tally w (mark w a x) xs by rfl,ih]
    unfold mark
    split <;> simp

theorem tallyEq (w : WordList) (qs : List Request) (i : Nat) (a : Array Nat) :
    (tally w a qs)[i]? = a[i]?.map (fun c => c+frequency w qs i) := by
  induction qs generalizing a with
  | nil => cases eq : a[i]? <;> simp [tally,frequency,eq]
  | cons x xs ih =>
    rw [show tally w a (x::xs) = tally w (mark w a x) xs by rfl,ih]
    cases h : legal w x with
    | false => simp [mark,h,frequency]
    | true =>
      by_cases same : x.2 = i
      · cases eq : a[i]? <;>
          simp [mark,h,Array.getElem?_modify,same,eq,frequency,Nat.succ_add,Nat.add_assoc]
      · simp [mark,h,Array.getElem?_modify,same,frequency,beq_eq_false_iff_ne.mpr same]

theorem length (w : WordList) (qs : List Request) (k : Nat) :
    (histogram w k qs).size = k := by rw [histogram,size,Array.size_replicate]

theorem read (w : WordList) (qs : List Request) {i k : Nat} (lt : i < k) :
    (histogram w k qs)[i]? = some (frequency w qs i) := by
  simp [histogram,tallyEq,lt]

theorem chunks (w : WordList) (xs ys : List Request) (a : Array Nat) :
    tally w a (xs++ys) = tally w (tally w a xs) ys := List.foldl_append

end Bank

end Tile

end RCompress.Brotli.Segment
