import RCompress.Formats.Deflate.AliasConflict

namespace RCompress.Deflate.Variant.Dual
open LZ Wire RCompress.Deflate.Dynamic

def oldPrice (ts : List Token) := Learn.charge ts + Learn.common ts

def price (ts : List Token) : Bool → Nat
  | false => oldPrice ts - count258 ts * saving (Training.train ts)
  | true => Learn.charge (Learn.sample true ts) + 5 * count258 ts + Learn.common ts

def estimate (ts : List Token) (f : Bool) := 3 + (code (Learn.book f ts)).length + price ts f

variable {ts : List Token} {h out : Bytes}

theorem old (ts : List Token) :
    oldPrice ts = (body (Training.train ts).ll (Training.train ts).dd ts).length := by
  rw [oldPrice,← Learn.regular,Learn.normal]

theorem second (valid : Ready fixedLL fixedD ts) :
    (shortest (Learn.book true ts) ts).length = (Learn.data true ts).length := by
  have input := Learn.safe valid true
  rw [← Learn.canonical,Learn.data,Learn.measure,Learn.measure]
  by_cases hit : prefer (Learn.book true ts) = true
  · rw [hit]
  have unavail : Variant.ordinary (Learn.book true ts) = 0 := by
    have le : (Learn.book true ts).literals.length ≤ 285 := by
      rw [Learn.book,(Training.sizes _).1,Learn.restrict valid]
      exact Nat.min_le_left ..
    rw [Variant.ordinary,PrefixCode.width,List.getElem?_eq_none le]
    rfl
  have ready := (Learn.cover input).1
  rw [Bool.eq_false_iff.mpr hit,Learn.identity] at ready ⊢
  have use := (Repair.possible input).mp ready
  rw [Learn.same (use.resolve_left (by omega))]

theorem exact (valid : Ready fixedLL fixedD ts) (f : Bool) :
    price ts f = (shortest (Learn.book f ts) ts).length := by
  cases f with
  | false =>
    rw [price,old,Learn.book,Learn.identity,← total (Learn.trained valid),Nat.add_sub_cancel]
  | true => rw [price,second valid,Learn.variant]

theorem estimate_eq (valid : Ready fixedLL fixedD ts) (f : Bool) :
    estimate ts f = (trial ts f).length := by
  simp only [estimate,exact valid,trial,close,List.length_cons,List.length_append];omega

theorem regular (ts : List Token) :
    (original ts).length = 3 + (code (Training.train ts)).length + oldPrice ts := by
  simp only [original,close,List.length_cons,List.length_append,old];omega

theorem strict_stream (source : Expands limits h ts out) :
    Stream .complete 32768 h out (strict ts) := by
  apply StreamBits.pack
  exact .last (.dynamic
    (Describe.Zeros.coder.ok _ (Training.counts ts) (Training.legal ts))
    ⟨_,strict_ready (fixed_ready source),source⟩)

theorem policy (source : Expands limits h ts out) {k : Nat} (room : out.length ≤ k)
    (tail : Bytes) :
    readStream .complete 32768 h k (encode ts++tail) =
      if switch ts then none else some (out,tail) := by
  split
  next active => exact rejects (fixed_ready source) active ..
  next inactive =>
    rw [encode,ite_eq_right inactive]
    exact stream_iff.mpr ⟨room,_,strict_stream source,rfl⟩

end RCompress.Deflate.Variant.Dual
