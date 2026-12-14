import RCompress.Cost.DonorHistory
import RCompress.Formats.Deflate.SpliceMany

namespace RCompress.Deflate.Variant.Donor
open LZ Wire RCompress.Deflate.Dynamic

variable {b : Books} {x : Choice} {ts : List Token} {bs head : Bits}

def piece (base : Base b) (ok : Can b x) (ts : List Token) (head : Bits) :=
  Splice.Piece.dynamic (head ++ body (revise base ok).ll (revise base ok).dd ts)

theorem sound (base : Base b) (ok : Can b x) (input : Events b.ll b.dd ts bs)
    (accept : permits ts x) (header : HeaderSpec .complete (revise base ok) head) :
    Splice.Spells .complete (piece base ok ts head) ts :=
  .dynamic header (body_encoding.mpr ⟨(available base ok input).mpr accept,rfl⟩)

theorem rank (base : Base b) (ok : Can b x) (input : Events b.ll b.dd ts bs)
    (accept : permits ts x) (head : Bits) (pos : Nat) :
    (piece base ok ts head).span pos =
      3 + baseline b ts + (head.length + price b ts x) := by
  rw [piece,Splice.Piece.span,List.length_append,predicted base ok input accept]
  omega

theorem direct_save (base : Base b) (ok : Can b x) (input : Events b.ll b.dd ts bs)
    (accept : permits ts x) (old head : Bits) (pos : Nat) :
    (piece base ok ts head).span pos < 3 + old.length + bs.length ↔
      head.length + price b ts x < old.length + count258 ts * (extension b+5) := by
  rw [rank base ok input accept,initial base input,multiplicity base input]
  omega

theorem constructive (base : Base b) (ok : Can b x) (input : Events b.ll b.dd ts bs)
    (accept : permits ts x) (pos : Nat) (last : Bool) :
    ∃ h, write .complete (revise base ok) menu = some h ∧
      Live.UnitBlock .complete pos last ts ((piece base ok ts h).bits pos last) ∧
      ((piece base ok ts h).bits pos last).length =
        3 + baseline b ts + (h.length + price b ts x) := by
  obtain ⟨h,written,header⟩ := writable base ok
  exact ⟨_,written,Splice.write (sound base ok input accept header) _ _,
    (Splice.Piece.size ..).trans (rank base ok input accept ..)⟩

end RCompress.Deflate.Variant.Donor
