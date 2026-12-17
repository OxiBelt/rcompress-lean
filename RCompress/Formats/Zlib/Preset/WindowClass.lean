import RCompress.Formats.Zlib.Preset.FirstDifference

namespace RCompress.Zlib.Preset
open Wire LZ

/-- Preflight catalogue comparison, independent of the queried header. -/
structure Comparison where
  sameId : Bool
  equalSlots : Nat
  deriving BEq, Repr

def inspectPair (cap : Nat) (d e : Bytes) : Comparison :=
  ⟨Adler.checksum d == Adler.checksum e,shared cap d e⟩

def compare := inspectPair 32768

theorem equalSlots (cap : Nat) (d e : Bytes) :
    (inspectPair cap d e).equalSlots = shared cap d e := rfl

def Comparison.allows (a : Comparison) (w b k : Nat) :=
  b < 2 || (a.sameId && need w b k ≤ a.equalSlots)

variable {m : Header} {d e : Bytes} {b k : Nat}

theorem idEq (d e : Bytes) :
    (compare d e).sameId ↔ Adler.digest d = Adler.digest e := by
  simp [compare,inspectPair,Adler.checksum_eq]

theorem capacity (d e : Bytes) : (compare d e).equalSlots ≤ 32768 := by
  rw [compare,equalSlots]
  exact (divergence 32768 d e).1

theorem applies (valid : m.Valid) (on : m.preset) :
    (compare d e).allows m.window b k ↔ Compatible m b k d e := by
  have bound := Nat.le_trans (windowSubset m.window b k) (window valid)
  rw [Comparison.allows,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,idEq,complete valid on,←through bound,compare,equalSlots]

theorem allWindows (valid : m.Valid) (on : m.preset) :
    (compare d e).allows m.window 5 3 ↔ Everywhere m d e :=
  (applies valid on).trans (all valid on).symm

theorem smallerWindow (valid : m.Valid) (on : m.preset)
    {m' : Header} (valid' : m'.Valid) (on' : m'.preset)
    (le : m'.window ≤ m.window) (same : Everywhere m d e) :
    Everywhere m' d e := by
  obtain ⟨id,agree⟩ := (fullWindow valid on).mp same
  exact (fullWindow valid' on').mpr ⟨id,smaller agree le⟩

end RCompress.Zlib.Preset
