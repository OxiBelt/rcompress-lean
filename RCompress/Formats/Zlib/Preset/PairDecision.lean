import RCompress.Formats.Zlib.Preset.DemandCode

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

def encode (p : Comparison) := if p.sameId then tier p.equalSlots else 0
def tag (d e : Bytes) := encode (Preset.compare d e)

def matchesQuery (code : Nat) (m : Header) (b k : Nat) := decide (demand m.info b k ≤ code)

variable {m : Header} {d e : Bytes}

theorem size (d e : Bytes) : tag d e < 11 := by
  rw [tag,encode]
  split
  next => exact Nat.lt_succ_of_le (bounds _).2
  next => decide

theorem zero (d e : Bytes) : tag d e = 0 ↔ Adler.digest d ≠ Adler.digest e := by
  have ge := (bounds (Preset.compare d e).equalSlots).1
  rw [tag,encode,Ne,←idEq]
  split
  next yes => simp only [yes,not_true_eq_false,iff_false];omega
  next no => exact ⟨fun _ => no,fun _ => rfl⟩

theorem eval (p : Comparison) (valid : m.Valid) (b k : Nat) :
    matchesQuery (encode p) m b k = p.allows m.window b k := by
  apply Bool.eq_iff_iff.mpr
  rw [matchesQuery,decide_eq_true_eq,lookup valid,encode,Comparison.allows,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  by_cases short : b < 2
  · simp [short]
  · have low := (bounds (need m.window b k)).1
    have iff : tier (need m.window b k) ≤ tier p.equalSlots ↔
        need m.window b k ≤ p.equalSlots := reflects (visibleRange valid b k)
    cases hit : p.sameId
    · simp [short];omega
    · simp [short,iff]

theorem exact (valid : m.Valid) (on : m.preset) (b k : Nat) :
    matchesQuery (tag d e) m b k ↔ Compatible m b k d e := by
  rw [tag,eval _ valid]
  exact Preset.applies valid on

theorem appliesAll (valid : m.Valid) (on : m.preset) :
    m.info+3 ≤ tag d e ↔ Everywhere m d e := by
  rw [all valid on,←exact valid on,matchesQuery,decide_eq_true_eq]
  simp [demand]

end Signature

end RCompress.Zlib.Preset
