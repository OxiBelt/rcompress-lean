import RCompress.Formats.Zstd.Reverse.DeferredTerminal
import RCompress.Formats.Zstd.Reverse.AnchorPayload

namespace RCompress.Zstd.Backward.Deferred
open LZ RCompress.Zstd.Quotient RCompress.Zstd.Joined

def bill (u : Bool) (r : Repeats) (ts : List Token) :=
  (tally (Anchor.groups r 0 ts)).bits +
    8*Stored.literalPrice u (Group.pool ts).length + Stored.overhead (Joined.count ts)

theorem substituted (r : Repeats) (ts : List Token) :
    (tally (Anchor.groups r 0 ts)).bits + explicitCost ts =
      (tally (Group.groups 0 ts)).bits + Deferred.finish r 0 ts := by
  have len : (Anchor.predict r (asks 0 ts)).length = (Group.groups 0 ts).length := by
    rw [Anchor.size,amount_eq,Joined.count_eq]
  have old : (Search.Compare.raw ts).length = (Group.groups 0 ts).length := List.length_map ..
  have eq := Anchor.offset len old
  rw [Search.Compare.raw,Search.Compare.identity] at eq
  rw [explicitCost,Search.Compare.raw,Anchor.spelling,Deferred.exact]
  exact eq

theorem equation (u : Bool) (r : Repeats) (ts : List Token) :
    bill u r ts + explicitCost ts =
      Stored.amount u ts + (report ts).paid + due (pending ts) r 0 := by
  have h := substituted r ts
  rw [Joined.exact,Deferred.finish] at h
  rw [bill,Stored.amount]
  omega

theorem project {v : Bytes} {ts : List Token} (r : Repeats)
    (ok : Expands Group.limits [] ts v) :
    bill (Wave.Alphabet.single v) r ts / 8 = Anchor.quote r ts := by
  have same : Wave.Alphabet.single v = Wave.Alphabet.single (Group.pool ts) :=
    Wave.Alphabet.mono ok
  rw [bill,same,Stored.exact_literals,← Anchor.count r 0 ts,Stored.divide]
  rfl

def settle (u : Bool) (r : Repeats) (ts : List Token) :=
  Stored.amount u ts + Deferred.finish r 0 ts - explicitCost ts

theorem independent (u : Bool) (r : Repeats) (ts : List Token) :
    settle u r ts = bill u r ts := by
  have eq := equation u r ts
  rw [settle,Deferred.finish];omega

end RCompress.Zstd.Backward.Deferred
