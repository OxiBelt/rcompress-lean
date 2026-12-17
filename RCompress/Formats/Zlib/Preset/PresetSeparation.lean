import RCompress.Formats.Zlib.Preset.ObservedBody

namespace RCompress.Zlib.Preset
open Wire LZ

variable {m : Header} {d e : Bytes} {b k : Nat}

/-- Every possible future wire at one valid FDICT header. -/
def Everywhere (m : Header) (d e : Bytes) : Prop :=
  ∀ k body, Zlib.decode (some d) k (m.bytes++body) = Zlib.decode (some e) k (m.bytes++body)

theorem complete (valid : m.Valid) (on : m.preset) :
    Compatible m b k d e ↔ b < 2 ∨
      (Adler.digest d = Adler.digest e ∧
       retain (need m.window b k) d = retain (need m.window b k) e) := by
  constructor
  · intro ok
    by_cases low : b < 2
    · exact Or.inl low
    exact Or.inr ⟨identify valid on (by omega) ok,
      (language (window valid)).mp (rawReplacement valid on ok)⟩
  · rintro (low|⟨id,same⟩)
    · exact tooShort valid on low _ _ _
    · exact acceptable valid on id same

theorem basis (valid : m.Valid) (on : m.preset) :
    Compatible m 5 3 d e ↔
      Adler.digest d = Adler.digest e ∧ retain m.window d = retain m.window e := by
  have eq : need m.window 5 3 = m.window := Nat.min_eq_left (window valid)
  rw [complete valid on,eq]
  simp

theorem all (valid : m.Valid) (on : m.preset) :
    Everywhere m d e ↔ Compatible m 5 3 d e := by
  constructor
  · exact fun ok body _ => ok 3 body
  · intro ok k body
    obtain ⟨id,eq⟩ := (basis valid on).mp ok
    have small := smaller eq (windowSubset m.window body.length k)
    exact acceptable valid on id small body (by omega)

theorem fullWindow (valid : m.Valid) (on : m.preset) :
    Everywhere m d e ↔
      Adler.digest d = Adler.digest e ∧ retain m.window d = retain m.window e :=
  (all valid on).trans (basis valid on)

theorem counterexample (valid : m.Valid) (on : m.preset) (ne : ¬Everywhere m d e) :
    ∃ body, (m.bytes++body).length ≤ 15 ∧
    Zlib.decode (some d) 3 (m.bytes++body) ≠ Zlib.decode (some e) 3 (m.bytes++body) := by
  have diff := mt (all valid on).mpr ne
  unfold Compatible at diff
  obtain ⟨body,h⟩ := Classical.not_forall.mp diff
  refine ⟨body,?_,fun same => h (fun _ => same)⟩
  have le : body.length ≤ 5+8 := by
    apply Nat.le_of_not_gt
    exact fun gt => h (fun len => (Nat.not_le.mpr gt len).elim)
  simp only [List.length_append,Header.bytes,List.length_cons,List.length_nil]
  omega

end RCompress.Zlib.Preset
