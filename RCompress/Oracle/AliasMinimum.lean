import RCompress.Oracle.AliasTranslate

namespace RCompress.Deflate.Variant.Enumeration
open LZ Wire RCompress.Deflate.Dynamic

def rate (us : List Token) :=
  (body (Training.train us).ll (Training.train us).dd us).length

def exhaustive (ts : List Token) :=
  (schedules ts).minOn rate (List.ne_nil_of_mem (uniform false ts))

variable {ts : List Token} {b : Books} {bs : Bits}

theorem minimum (other : Events b.ll b.dd ts bs) :
    rate (exhaustive ts) ≤ bs.length := by
  obtain ⟨_,mem,ready,amount⟩ := forward other
  have best := Learn.price (range (Repair.fallback other) mem) ready
  rw [amount] at best
  exact Nat.le_trans (List.apply_minOn_le_of_mem mem) best

theorem attained (valid : Ready fixedLL fixedD ts) :
    let b := Training.train (exhaustive ts)
    ∃ bs, Events b.ll b.dd ts bs ∧ bs.length = rate (exhaustive ts) := by
  have mem : exhaustive ts ∈ schedules ts := List.minOn_mem ..
  exact backward mem (Learn.trained (range valid mem))

theorem agrees (valid : Ready fixedLL fixedD ts) :
    rate (exhaustive ts) = (Learn.fast ts).length := by
  rw [Learn.fast_eq valid]
  obtain ⟨_,hit,size⟩ := attained valid
  exact Nat.le_antisymm (minimum (Learn.minimum valid).1) (size ▸ Learn.optimal hit)

end RCompress.Deflate.Variant.Enumeration
