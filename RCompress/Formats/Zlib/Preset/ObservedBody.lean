import RCompress.Formats.Zlib.Preset.HeaderReplacement

namespace RCompress.Zlib.Preset
open Wire LZ

variable {m : Header} {b k : Nat} {d e raw out : Bytes}

theorem fixedInput (valid : m.Valid) (on : m.preset) :
    Zlib.decode (some e) k (m.bytes ++ envelope d raw out) = some out ↔
      out.length ≤ k ∧ Adler.digest d = Adler.digest e ∧
      Deflate.Stream .complete m.window e out raw := by
  rw [decode valid on]
  constructor
  · rintro ⟨le,other,eq,o⟩
    obtain ⟨id,rfl⟩ := injective eq
    exact ⟨le,id,o⟩
  · rintro ⟨le,id,ok⟩
    exact ⟨le,raw,by rw [envelope,envelope,id],ok⟩

theorem rawReplacement (valid : m.Valid) (on : m.preset)
    (agree : Compatible m b k d e) :
    Within .complete m.window b k d e := by
  intro payload result len room
  have budget (x : Bytes) : (envelope x payload result).length ≤ b+8 := by rw [size];omega
  constructor
  · intro ok
    have got := (fixedInput (k := k) (d := d) valid on).mpr ⟨room,rfl,ok⟩
    rw [agree _ (budget _)] at got
    exact ((fixedInput valid on).mp got).2.2
  · intro ok
    have got := (fixedInput (k := k) (d := e) valid on).mpr ⟨room,rfl,ok⟩
    rw [←agree _ (budget _)] at got
    exact ((fixedInput valid on).mp got).2.2

theorem separateBody (valid : m.Valid) (on : m.preset) {i : Nat}
    (live : i < need m.window b k) (diff : slot d i ≠ slot e i) :
    ∃ body : Bytes, body.length ≤ b+8 ∧ body.length ≤ 13 ∧
      Zlib.decode (some d) k (m.bytes++body) ≠ Zlib.decode (some e) k (m.bytes++body) := by
  obtain ⟨len,out,le,win⟩ := separates .complete (window valid) live diff
  have small := (length (range live).2.2.1).2
  rcases win with ⟨yes,no⟩|⟨yes,no⟩
  · refine ⟨envelope d (probe i) out,by rw [size];omega,by rw [size];omega,?_⟩
    intro eq
    have got := (fixedInput (k := k) (d := d) valid on).mpr ⟨le,rfl,yes⟩
    rw [eq] at got
    exact no (((fixedInput valid on).mp got).2.2)
  · refine ⟨envelope e (probe i) out,by rw [size];omega,by rw [size];omega,?_⟩
    intro eq
    have got := (fixedInput (k := k) (d := e) valid on).mpr ⟨le,rfl,yes⟩
    rw [←eq] at got
    exact no (((fixedInput valid on).mp got).2.2)

end RCompress.Zlib.Preset
