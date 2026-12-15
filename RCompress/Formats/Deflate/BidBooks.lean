import RCompress.Prefix.BidQuality
import RCompress.Formats.Deflate.Trained

namespace RCompress.Deflate.BidBook
open PrefixCode LZ RCompress.Deflate.Dynamic

theorem ready {n : Nat} (room : n ≤ 2^15) (es : List Nat) :
    PM.Sparse (histogram n es) (Bid.train 15 n es) 15 :=
  Bid.sparse_ok (by decide) (Nat.le_trans (PM.active_bound _) (by simpa))

def learn (ts : List Token) : Books where
  literals := Bid.train 15 (Training.llCount ts) (Training.left ts)
  distances := Bid.train 15 (Training.ddCount ts) (Training.right ts)
  left := (ready (Training.ll_room ts) _).fits
  right := (ready (Training.dd_room ts) _).fits

theorem counts (ts : List Token) : CountsOK (learn ts) := by
  have ll : (learn ts).literals.length = Training.llCount ts :=
    (ready (Training.ll_room ts) _).size.trans (histogram_size ..)
  have dd : (learn ts).distances.length = Training.ddCount ts :=
    (ready (Training.dd_room ts) _).size.trans (histogram_size ..)
  rw [CountsOK,ll,dd]
  have := Training.ll_limits ts
  have := Training.dd_limits ts
  omega

theorem legal (ts : List Token) :
    Legal .complete (learn ts).literals (learn ts).distances := by
  have ll := ready (Training.ll_room ts) (Training.left ts)
  have endCode : 256 < Training.llCount ts := (Training.ll_limits ts).1
  exact ⟨(ll.support _).mpr (occurrence.mpr ⟨endCode,Training.end_used ts⟩),
    Or.inr ll.shape,Or.inr (ready (Training.dd_room ts) _).shape⟩

theorem trained {h out : Bytes} {ts : List Token} (valid : Expands limits h ts out) :
    Ready (learn ts).ll (learn ts).dd ts := by
  apply Training.ready _ valid
  · intro i mem
    exact ((ready (Training.ll_room ts) (Training.left ts)).support i).mpr
      (occurrence.mpr ⟨Training.extent_live (Training.left_range valid) _ mem,mem⟩)
  · intro i mem
    exact ((ready (Training.dd_room ts) (Training.right ts)).support i).mpr
      (occurrence.mpr ⟨Training.extent_live (Training.right_range valid) _ mem,mem⟩)

end RCompress.Deflate.BidBook
