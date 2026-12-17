import RCompress.Formats.Brotli.Segmentation.SnapshotHistogram

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

namespace Bank

def advance (w : WordList) (hist : Array Nat) (st : Bill × Array Bill) (i : Nat) :=
  let next := tick st.1 (columns w i) (hist[i]?.getD 0)
  (next,st.2.push next)

def collect (w : WordList) (hist : Array Nat) (requests n : Nat) : Bill × Array Bill :=
  let initial := Bill.mk 0 0 requests
  (List.range n).foldl (advance w hist) (initial,#[initial])

def sweep (w : WordList) (qs : List Request) (k : Nat) : Array Bill :=
  let hist := histogram w k qs
  (collect w hist qs.length k).2

theorem partialEq (w : WordList) (qs : List Request) {n k : Nat} (fit : n ≤ k) :
    collect w (histogram w k qs) qs.length n =
      (price w n qs,((List.range (n+1)).map fun i => price w i qs).toArray) := by
  induction n with
  | zero => simp [zero,collect]
  | succ i ih =>
    have step : collect w (histogram w k qs) qs.length (i+1) =
        advance w (histogram w k qs)
          (collect w (histogram w k qs) qs.length i) i := by
      simp [collect,List.range_succ]
    rw [step,ih (by omega)]
    simp only [advance,read w qs (show i < k from fit),Option.getD_some,update]
    rw [List.range_succ (n := i+1),List.map_append]
    simp

theorem sweepEq (w : WordList) (qs : List Request) (k : Nat) :
    (sweep w qs k).toList = (List.range (k+1)).map fun i => price w i qs := by
  simp only [sweep,partialEq w qs (Nat.le_refl k),List.toList_toArray]

theorem limits (w : WordList) (qs : List Request) (k : Nat) :
    (sweep w qs k).size = k+1 ∧ (histogram w k qs).size = k ∧
      ∀ i, i ≤ k → (sweep w qs k)[i]? = some (price w i qs) := by
  simp only [sweep,partialEq w qs (Nat.le_refl k),List.size_toArray,List.length_map,
    List.length_range,length,true_and]
  intro i h
  simp [List.getElem?_range (show i < k+1 by omega)]

end Bank

end Tile

end RCompress.Brotli.Segment
