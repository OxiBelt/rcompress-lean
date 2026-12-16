import RCompress.Algorithms.Waves.PriceGate

namespace RCompress.LZ.Wave.Joint.Gate
variable {σ τ : Type} (g : Tariff σ τ) (allow : Token → Bool)
  (w cap i : Nat) (read : Lookup σ τ)

theorem skip (t : Token) :
    proposals (g.restrict allow) w cap i read t =
      if allow t then proposals g w cap i read t else [] := by
  cases ok : allow t <;> simp [proposals,Tariff.restrict,ok]

theorem passed (ts : List Token) :
    ts.flatMap (proposals (g.restrict allow) w cap i read) =
      (ts.filter allow).flatMap (proposals g w cap i read) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,skip,ih,List.filter_cons]
    split
    · rw [List.flatMap_cons]
    · exact List.nil_append _

theorem untouched {ts : List Token} (ok : ∀ t ∈ ts, allow t) :
    ts.flatMap (proposals (g.restrict allow) w cap i read) =
      ts.flatMap (proposals g w cap i read) := by
  rw [passed,List.filter_eq_self.mpr ok]

theorem absent {ts : List Token} (ok : ∀ t ∈ ts, ¬allow t) :
    ts.flatMap (proposals (g.restrict allow) w cap i read) = [] := by
  rw [passed,List.filter_eq_nil_iff.mpr ok]
  rfl

def visits (cap i : Nat) (read : Lookup σ τ) (ts : List Token) :=
  ((ts.filter (fits cap)).map fun t => (read (i+t.size)).length).sum

theorem no_extra (ts : List Token) :
    visits cap i read (ts.filter allow) ≤ visits cap i read ts := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    cases a : allow t <;> cases f : fits cap t <;>
      simp [visits,a,f] at * <;> omega

end RCompress.LZ.Wave.Joint.Gate
