import RCompress.Formats.Zlib.Preset.EarliestSeparator

namespace RCompress.Zlib.Preset
open Wire LZ

def bodyAt (d : Bytes) (i : Nat) :=
  envelope d (probe i) (periodic d (i+1) 3)

def separate (m : Header) (k : Nat) (d e : Bytes) : Option Bytes :=
  let c := compare d e
  if c.sameId then
    if c.equalSlots < m.window ∧ 3 ≤ k then
      some (bodyAt (if c.equalSlots < d.length then d else e) c.equalSlots)
    else none
  else some (envelope d vacant [])

variable {m : Header} {d e : Bytes} {k i : Nat}

theorem idSeparation (valid : m.Valid) (on : m.preset) (k : Nat)
    (different : Adler.digest d ≠ Adler.digest e) :
    let file := m.bytes ++ envelope d vacant []
    Zlib.decode (some d) k file ≠ Zlib.decode (some e) k file := by
  intro file eq
  have ok := (fixedInput (k := k) (d := d) valid on).mpr
    ⟨Nat.zero_le _,rfl,vacantRaw m.window d⟩
  change Zlib.decode (some d) k file = some [] at ok
  rw [eq] at ok
  exact different (((fixedInput valid on).mp ok).2.1)

theorem orientation (valid : m.Valid) (on : m.preset) (small : i < m.window)
    (credit : 3 ≤ k) (hit : i < d.length) (diff : slot d i ≠ slot e i) :
    Zlib.decode (some d) k (m.bytes++bodyAt d i) ≠
      Zlib.decode (some e) k (m.bytes++bodyAt d i) := by
  have ok := (parsed.mp (present .complete hit small (window valid))).2
  have ready := (fixedInput (k := k) (d := d) valid on).mpr ⟨by simpa,rfl,ok⟩
  intro same
  rw [bodyAt] at same
  rw [same] at ready
  have other := ((fixedInput valid on).mp ready).2.2
  have cap := Nat.lt_of_lt_of_le small (window valid)
  exact diff ((firstByte cap ok).2.2.symm.trans (firstByte cap other).2.2)

theorem firstDiff (small : (compare d e).equalSlots < 32768) :
    slot d (compare d e).equalSlots ≠ slot e (compare d e).equalSlots := by
  rw [compare,equalSlots] at small ⊢
  exact (divergence 32768 d e).2.2 small

end RCompress.Zlib.Preset
