import RCompress.Formats.Zstd.Reverse.DeferredEquation
import RCompress.Formats.Zstd.Reverse.ChoiceLedger

namespace RCompress.Zstd.Backward.Deferred
open LZ RCompress.Zstd.Quotient

theorem offsets_all {ts : List Token} {vs : List Nat}
    (len : vs.length = Joined.count ts) : offsets (fill ts vs) = vs := by
  induction ts generalizing vs with
  | nil =>
    have e := List.eq_nil_of_length_eq_zero (show vs.length = 0 from len)
    subst vs;rfl
  | cons t ts ih =>
    cases t with
    | lit => exact ih len
    | copy d k =>
      cases vs with
      | nil => contradiction
      | cons v vs => exact congrArg (v::·) (ih (Nat.succ.inj len))

def reference (u : Bool) (r : Repeats) (ts : List Token) :=
  Backward.price u (fill ts (Anchor.predict r (asks 0 ts)))

theorem direct (u : Bool) (r : Repeats) (ts : List Token) :
    reference u r ts = bill u r ts := by
  have len := (Anchor.size r (asks 0 ts)).trans (amount_eq 0 ts)
  rw [reference,Backward.price,← Backward.agrees,tagged,tokens_fill,offsets_all len,
    bill,Anchor.spelling]

theorem best {ts : List Token} {r t : Repeats} {vs : List Nat} (u : Bool)
    (real : Realizes r (asks 0 ts) vs t) :
    bill u r ts ≤ Backward.price u (fill ts vs) := by
  have lo := (Anchor.bracket real).1
  have h := amount_eq 0 ts
  have sizes := (Anchor.size r (asks 0 ts)).trans h
  have actual := real.length.trans h
  have eq := Anchor.offset (sizes.trans (Joined.count_eq ts 0).symm)
    (actual.trans (Joined.count_eq ts 0).symm)
  rw [bill,Anchor.spelling,Backward.price,← Backward.agrees,tagged,tokens_fill,offsets_all actual]
  omega

theorem three (u : Bool) (r : Repeats) (ts : List Token) :
    settle u r ts = reference u r ts :=
  (independent u r ts).trans (direct u r ts).symm

end RCompress.Zstd.Backward.Deferred
