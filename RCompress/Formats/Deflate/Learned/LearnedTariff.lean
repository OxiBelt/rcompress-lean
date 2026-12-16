import RCompress.Formats.Deflate.Learned.LearnedBlock
import RCompress.Formats.Deflate.JointWire
import RCompress.Cost.DynamicFees

namespace RCompress.Deflate.Learned
open LZ Wave Wave.Joint RCompress.Wire RCompress.Deflate.Dynamic

abbrev Request := JointFixed.Request
abbrev Entry := Flat.Entry

namespace Model

def endBits (b : Model) := PrefixCode.width b.books.literals 256

def fixed (b : Model) := 3+b.fields.length+b.endBits

def rate (b : Model) (r : Request) := Reprice.fees b.books (Reprice.hard r.source)
def tariff (b : Model) (r : Request) := Flat.tariff (b.rate r) b.fixed

def bitCount (b : Model) (ts : List Token) := (b.encode true ts).length

def ceiling (b : Model) (r : Request) := Reprice.hard r.source+b.fixed

def estimate (b : Model) (r : Request) (ts : List Token) :=
  Reprice.paid b.books (Reprice.hard r.source) ts + b.fixed

variable {b : Model} {r : Request} {ts : List Token} {n : Nat}

theorem end_present (b : Model) : b.books.ll.active 256 := by
  obtain ⟨_,_,ok⟩ := b
  cases ok with
  | trees _ _ _ _ valid => exact valid.1

theorem quote (b : Model) (r : Request) (ts : List Token) (n : Nat) :
    (b.tariff r).Prices ts n ↔ b.estimate r ts = n := Flat.price

theorem accepts (legal : Expands Deflate.limits r.history ts r.source) :
    b.estimate r ts < b.ceiling r ↔ b.Supported ts := by
  rw [estimate,ceiling,Nat.add_lt_add_iff_right]
  exact ⟨Reprice.ready_below legal b.end_present,Reprice.below legal⟩

theorem bits (b : Model) (ts : List Token) :
    b.bitCount ts = 3+b.fields.length+(b.payload ts).length := by
  rw [bitCount,encode,List.length_append,lead]
  simp;omega

theorem price (ok : b.Supported ts) (r : Request) : b.estimate r ts = b.bitCount ts := by
  rw [estimate,bits,payload,Reprice.payload ok (Reprice.hard r.source),fixed,endBits]
  omega

theorem gap (legal : Expands Deflate.limits r.history ts r.source)
    (inactive : ¬b.Supported ts) {us : List Token}
    (other : Expands Deflate.limits r.history us r.source) (live : b.Supported us) :
    b.bitCount us < b.estimate r ts := by
  rw [← price live r]
  exact Nat.lt_of_lt_of_le ((accepts other).mpr live) (Nat.le_of_not_gt
    (fun h => inactive ((accepts legal).mp h)))

theorem limit (ok : b.Supported ts) (legal : Expands Deflate.limits r.history ts r.source) :
    b.bitCount ts ≤ 15*r.source.length + b.fixed := by
  rw [← price ok r,estimate]
  exact Nat.add_le_add_right (Reprice.ceiling legal ok _) _

end Model
end RCompress.Deflate.Learned
