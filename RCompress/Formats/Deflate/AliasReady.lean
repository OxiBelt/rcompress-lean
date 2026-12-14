import RCompress.Cost.AliasTotals
import RCompress.Formats.Deflate.AliasBase

namespace RCompress.Deflate.Variant
open Wire LZ RCompress.Deflate.Dynamic

namespace Repair
variable {ll dd : Alphabet} {i : Item} {ts : List Token} {bs : Bits} {b : Books}

theorem fixed_copy {n d : Nat} (low : 3 ≤ n) (high : n ≤ 258)
    (valid : 1 ≤ d) (fit : d ≤ 32768) : permitted fixedLL fixedD (some (.copy d n)) := by
  have lo := length_range low high
  have hi := distance_range valid fit
  exact ⟨low,high,valid,fit,show lengthSymbol n < 288 by omega,
    show Band.find d offsets < 2^5 by omega⟩

theorem fixed_one (event : Event ll dd i bs) : permitted fixedLL fixedD i := by
  rcases encoding.mp event with ⟨ok,_⟩|⟨_,rfl,⟨lo,hi,_⟩,_⟩
  · match i with
    | none => exact show 256 < 288 by decide
    | some (.lit x) => exact show x.toNat < 288 by have := x.toNat_lt;omega
    | some (.copy d n) => exact fixed_copy ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1
  · exact fixed_copy (by decide) (by decide) lo hi

theorem fallback (body : Events ll dd ts bs) : Ready fixedLL fixedD ts := by
  induction body with
  | endCode stop => exact ⟨fixed_one stop,by simp⟩
  | next one _ ih => exact ready_cons.mpr ⟨fixed_one one,ih⟩

theorem possible (body : Events b.ll b.dd ts bs) :
    Ready b.ll b.dd ts ↔ 0 < ordinary b ∨ count258 ts = 0 := by
  induction body with
  | endCode stop =>
    have ok : permitted b.ll b.dd none := by
      rcases encoding.mp stop with ⟨ok,_⟩|⟨_,eq,_⟩
      · exact ok
      · contradiction
    simp [Ready,ok,count258]
  | @next t ts x y one _ ih =>
    rw [ready_cons,ih]
    rcases encoding.mp one with ⟨ok,rfl⟩|⟨_,eq,extra,rfl⟩
    · cases t with
      | lit b => simp [ok,count258]
      | copy d n =>
        by_cases full : n = 258
        · subst n;exact iff_of_true ⟨ok,Or.inl ((strict_iff ..).mp ok).2⟩
            (Or.inl ((strict_iff ..).mp ok).2)
        · simp [ok,count258,full]
    · cases eq
      have yes := ((extra_iff ..).mp extra).1
      rw [strict_iff,count258,ite_eq_left rfl]
      simp [yes];exact Or.inl

end Repair
end RCompress.Deflate.Variant
