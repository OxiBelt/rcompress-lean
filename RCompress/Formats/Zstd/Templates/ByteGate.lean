import RCompress.Formats.Zstd.Templates.OfferMinimum

namespace RCompress.Zstd.Templates
open Wire Huffman

/-- Optional preflight for resident input slices. Misses use the
    general reader once. A failed flat check needs no literal output. -/
def guarded (b : Book) (h : Literals.Header) (data : Array UInt8) : Option Bytes :=
  match Pairs.identify b with
  | none => Literals.streams h b data.toList
  | some a =>
    if h.four then
      if Pairs.probeFour h.size data then Pairs.decodeFour a h.size data.toList else none
    else if Pairs.checkArray h.size data then Pairs.independent a h.size data.toList else none

theorem retainOption (x : Option Bytes) : (if x.isSome then x else none) = x := by
  cases x <;> rfl

private theorem verified {ok : Bool} {x y : Option Bytes}
    (eq : x = y) (checked : y.isSome = ok) : (if ok then x else none) = y := by
  rw [eq,← checked,retainOption]

theorem guarded_eq (b : Book) (h : Literals.Header) (xs : Array UInt8) :
    guarded b h xs = Literals.streams h b xs.toList := by
  unfold guarded
  cases hit : Pairs.identify b with
  | none => rfl
  | some a =>
    have bEq := Pairs.identify_iff.mp hit
    subst b
    unfold Literals.streams
    cases h.four
    · exact verified (Pairs.independent_eq a h.size xs.toList) (Pairs.probe a h.size xs)
    · exact verified (Pairs.decodeFour_eq a h.size xs.toList) (Pairs.validate a h.size xs)

theorem guarded_spec {b : Book} {h : Literals.Header} {xs : Array UInt8} {out : Bytes} :
    guarded b h xs = some out ↔ Literals.Streams h b out xs.toList := by
  rw [guarded_eq,Literals.streams_iff]

end RCompress.Zstd.Templates
