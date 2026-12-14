import RCompress.Algorithms.DonorSelect
import RCompress.Formats.Deflate.ZeroHeader

namespace RCompress.Deflate.Variant.Donor
open LZ Wire RCompress.Deflate.Dynamic

variable {b : Books} {x : Choice} {ts : List Token} {bs head : Bits}

def fee (base : Base b) (coder : Describe.Coder) (x : Allowed b) :=
  (coder.encode (revise base x.property)).length

def winner (base : Base b) (ts : List Token) (coder : Describe.Coder) :=
  choose base ts (fee base coder)

def result (base : Base b) (ts : List Token) (coder : Describe.Coder) :=
  let best := winner base ts coder
  piece base best.property ts (coder.encode (revise base best.property))

theorem spells (base : Base b) (input : Events b.ll b.dd ts bs) (coder : Describe.Coder) :
    Splice.Spells .complete (result base ts coder) ts := by
  let best := winner base ts coder
  have ok := valid base best.property
  exact sound base best.property input (selected base ts (fee base coder)).1
    (coder.ok _ ok.1 ok.2)

theorem best_coder (base : Base b) (input : Events b.ll b.dd ts bs)
    (coder : Describe.Coder) (ok : Can b x) (keep : permits ts x) (pos : Nat) :
    (result base ts coder).span pos ≤
      (piece base ok ts (coder.encode (revise base ok))).span pos := by
  obtain ⟨yes,best⟩ := selected base ts (fee base coder)
  rw [result]
  rw [rank base (winner base ts coder).property input yes,rank base ok input keep]
  exact Nat.add_le_add_left (best ⟨x,ok⟩ keep) _

def precise (base : Base b) (ts : List Token) := result base ts Describe.Zeros.coder

/-- Minimize over all eligible edits and all legal descriptions of their updated books. -/
theorem optimal (base : Base b) (input : Events b.ll b.dd ts bs) (ok : Can b x)
    (header : HeaderSpec .complete (revise base ok) head) {data : Bits}
    (bodyOk : BodySpec (revise base ok).ll (revise base ok).dd ts data) (pos : Nat) :
    (precise base ts).span pos ≤ (Splice.Piece.dynamic (head++data)).span pos := by
  obtain ⟨yes,rfl⟩ := body_encoding.mp bodyOk
  have keep := (available base ok input).mp yes
  have counts := valid base ok
  apply Nat.le_trans (best_coder base input Describe.Zeros.coder ok keep pos)
  have le := Describe.Zeros.optimal counts.1 counts.2 header
  simp only [piece,Splice.Piece.span,List.length_append,Describe.Zeros.coder]
  omega

theorem release (base : Base b) (input : Events b.ll b.dd ts bs) (pos : Nat) (last : Bool) :
    Live.UnitBlock .complete pos last ts ((precise base ts).bits pos last) :=
  Splice.write (spells base input _) _ _

end RCompress.Deflate.Variant.Donor
