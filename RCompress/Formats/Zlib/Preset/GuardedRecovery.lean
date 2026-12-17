import RCompress.Formats.Zlib.Preset.TokenEnvelope

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

def fallback (width : Nat) (m : Header) (k : Nat) (body : Bytes) (xs : List Image) : Answer :=
  match parse width body with
  | none => .absent
  | some t =>
    if ready t m.window k then trial t m.window k xs else .absent

theorem same (width : Nat) (m : Header) (k : Nat) (body : Bytes) (xs : List Image) :
    fallback width m k body xs = Catalogue.evaluate m k body xs := by
  have ok := solution (cached m.window k body) xs
  rw [fallback]
  cases parsed : parse width body with
  | none =>
    refine Answer.unique ?_ ok
    rintro y ⟨a,_,valid⟩
    rw [cached,absent parsed] at valid
    contradiction
  | some t =>
    have form := exact.mp parsed
    change (if ready t m.window k then trial t m.window k xs else .absent) = _
    split
    · exact exactTrial form m k xs
    next denied =>
      refine Answer.unique ?_ ok
      rintro y ⟨a,_,valid⟩
      have h := (direct form).mp valid
      exact denied (grant h.1 h.2.1)

theorem noParse {width : Nat} {body : Bytes} (bad : parse width body = none)
    (m : Header) (k : Nat) (xs : List Image) :
    Catalogue.evaluate m k body xs = .absent := by
  rw [←same width,fallback,bad]

theorem refill (left right : Nat) (m : Header) (k : Nat) (body : Bytes) (xs : List Image) :
    fallback left m k body xs = fallback right m k body xs := by rw [same,same]

end Project

end Catalogue

end RCompress.Zlib.Preset
