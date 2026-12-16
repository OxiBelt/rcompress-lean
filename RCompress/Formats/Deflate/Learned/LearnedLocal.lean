import RCompress.Formats.Deflate.Learned.LearnedSupport
import RCompress.Algorithms.Waves.RestrictedTariff

namespace RCompress.Deflate.Learned.Model
open LZ Wave Wave.Joint RCompress.Wire

def enabled (b : Model) : Token → Bool
  | .lit u => decide (0 < PrefixCode.width b.books.literals u.toNat)
  | .copy d n => decide (0 < PrefixCode.width b.books.literals (lengthSymbol n) ∧
      0 < Learned.width b.books (symbol d))

def cheap (b : Model) (t : Token) := decide (Reprice.fees b.books 49 t < 49)

variable {b : Model} {t : Token} {ts : List Token} {h out : Bytes}

theorem permission (valid : permitted fixedLL fixedD (some t)) :
    b.enabled t ↔ permitted b.books.ll b.books.dd (some t) := by
  cases t with
  | lit => exact decide_eq_true_iff
  | copy d n =>
    simp only [enabled,decide_eq_true_eq]
    exact ⟨fun h => ⟨valid.1,valid.2.1,valid.2.2.1,valid.2.2.2.1,h⟩,fun h => h.2.2.2.2⟩

theorem one (ok : permitted b.books.ll b.books.dd (some t)) (z : Nat) :
    Reprice.fees b.books z t ≤ 48 := by
  have h := (Training.field_limit ok).2
  rw [Training.field_eq ok] at h
  rw [Reprice.emits ok]
  exact h

theorem local_price (valid : permitted fixedLL fixedD (some t)) :
    b.cheap t = b.enabled t := by
  apply Bool.eq_iff_iff.mpr
  rw [cheap,decide_eq_true_eq,permission valid]
  exact ⟨Reprice.permitted_below valid,fun ok => Nat.lt_succ_of_le (one ok 49)⟩

theorem supported_iff (b : Model) (ok : Expands Deflate.limits h ts out) :
    Tariff.Inside b.enabled ts ↔ b.Supported ts := by
  constructor
  · exact fun yes => ⟨b.end_present,fun t mem =>
      (permission ((fixed_ready ok).2 t mem)).mp (yes t mem)⟩
  · exact fun yes t mem => (permission ((fixed_ready ok).2 t mem)).mpr (yes.2 t mem)

theorem complete (b : Model) {r : Request} (valid : Expands Deflate.limits r.history ts r.source) :
    ts.all b.enabled = decide (b.estimate r ts < b.ceiling r) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,decide_eq_true_eq,accepts valid]
  exact b.supported_iff valid

end RCompress.Deflate.Learned.Model
