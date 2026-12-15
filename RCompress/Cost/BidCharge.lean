import RCompress.Formats.Deflate.BidBooks

namespace RCompress.Deflate.BidBook
open PrefixCode LZ RCompress.Deflate.Dynamic

def margin (ts : List Token) :=
  Bid.budget (histogram (Training.llCount ts) (Training.left ts)) +
  Bid.budget (histogram (Training.ddCount ts) (Training.right ts))

def bits (b : Books) (ts : List Token) :=
  PrefixCode.bill b.literals (Training.left ts) +
  PrefixCode.bill b.distances (Training.right ts) + Training.extras ts

variable {ts : List Token} {b : Books} {h out : Bytes}

theorem exact (b : Books) (ts : List Token) :
    bits b ts = (body b.ll b.dd ts).length := (Training.body_price ..).symm

theorem price (valid : Expands limits h ts out) (live : Ready b.ll b.dd ts) :
    bits (learn ts) ts ≤ bits b ts + margin ts := by
  obtain ⟨left,right⟩ := Training.active _ live
  have l := Bid.quality (by decide) (Training.ll_room ts)
    (Training.extent_live (Training.left_range valid)) b.left left
  have r := Bid.quality (by decide) (Training.dd_room ts)
    (Training.extent_live (Training.right_range valid)) b.right right
  simp only [bits,margin,learn]
  omega

theorem comparison (valid : Expands limits h ts out) :
    bits (Training.train ts) ts ≤ bits (learn ts) ts ∧
    bits (learn ts) ts ≤ bits (Training.train ts) ts + margin ts :=
  ⟨by rw [exact,exact];exact Training.minimum valid _ (trained valid),price valid (Training.trained valid)⟩

end RCompress.Deflate.BidBook
