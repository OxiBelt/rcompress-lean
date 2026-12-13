import RCompress.Algorithms.Credit.SpanTransfer
import RCompress.Formats.Deflate.LiveRead
import RCompress.Cost.SpanMinimum

namespace RCompress.Deflate.Context
open Wire LZ

/-- A complete raw spelling with independently described ignored padding. -/
def Spells (rule : Dynamic.Rule) (raw : Bytes) (ts : List Token) :=
  ∃ bits pad, Live.Path rule 0 .entry bits ts ∧ pad.length < 8 ∧ unpack raw = bits++pad

variable {rule : Dynamic.Rule} {bs h g xs : Bytes} {ts us : List Token} {w v : Nat}

theorem parse (refill : Nat) :
    (Live.tokens rule refill bs).1 = .done ts [] ↔ Spells rule bs ts := by
  rw [Live.token_iff]
  simp [Spells]

theorem Spells.unique (a : Spells rule bs ts) (b : Spells rule bs us) : ts = us := by
  have eq := ((parse 8).mpr a).symm.trans ((parse 8).mpr b)
  cases eq;rfl

theorem split : Stream rule w h xs bs ↔
    ∃ ts, Spells rule bs ts ∧ Expands (Fused.policy w) h ts xs := by
  constructor
  · rintro ⟨data,pad,ok,len,eq⟩
    obtain ⟨_,shape,valid⟩ := Live.stream_path ok
    exact ⟨_,⟨_,_,shape,len,eq⟩,valid⟩
  · rintro ⟨_,⟨data,pad,shape,len,eq⟩,valid⟩
    exact ⟨_,_,Live.path_stream _ _ _ _ _ shape valid,len,eq⟩

theorem Spells.output (shape : Spells rule bs ts) :
    Stream rule w h xs bs ↔ Expands (Fused.policy w) h ts xs := by
  rw [split]
  exact ⟨fun ⟨_,s,ok⟩ => shape.unique s ▸ ok,fun ok => ⟨_,shape,ok⟩⟩

theorem swap (shape : Spells rule bs ts) (valid : Stream rule w h xs bs) :
    Stream rule v g xs bs ↔
      (Credit.bill ts).reach ≤ v ∧ (Credit.bill ts).seed ≤ g.length ∧
        Credit.Agree (Credit.Touches ts) h g := by
  have ok := shape.output.mp valid
  obtain ⟨kinds,_,amount⟩ := Credit.possible.mp ⟨_,ok⟩
  rw [shape.output]
  constructor
  · intro same
    obtain ⟨_,fit,cap⟩ := Credit.possible.mp ⟨_,same⟩
    exact ⟨Nat.le_trans cap (Nat.min_le_right ..),fit,(Credit.iff_same ok same).mp rfl⟩
  · rintro ⟨max,fit,agree⟩
    have bound : (Credit.bill ts).reach ≤ (Fused.policy v).window :=
      Nat.le_min.mpr ⟨Nat.le_trans amount (Nat.min_le_left ..),max⟩
    have first := Credit.renew ok (Fused.policy v) rfl rfl bound (g := h) rfl
    exact (Credit.same_iff first g).mpr ⟨fit,agree⟩

theorem detach (shape : Spells rule bs ts) (valid : Stream rule w h xs bs) :
    Stream rule 32768 [] xs bs ↔ (Credit.bill ts).seed = 0 := by
  rw [swap shape valid]
  have bound := (Credit.possible.mp ⟨_,shape.output.mp valid⟩).2.2
  constructor
  · intro ok;exact Nat.eq_zero_of_le_zero ok.2.1
  · intro free
    refine ⟨Nat.le_trans bound (Nat.min_le_left ..),Nat.le_of_eq free,fun i mem => ?_⟩
    have := Credit.below mem
    omega

end RCompress.Deflate.Context
