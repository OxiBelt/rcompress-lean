import RCompress.Formats.Zlib.Preset.AllowedPresets

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

variable {m : Header} {sup : Option Bytes} {src body out : Bytes} {k : Nat}

theorem headExists (hit : Zlib.decode sup k src = some out) : Header.read src ≠ none := by
  intro bad
  simp [Zlib.decode,Zlib.read,bad] at hit

theorem presetExists (ok : m.Valid) (on : m.preset)
    (hit : Zlib.decode sup k (m.bytes++body) = some out) :
    ∃ d rest, sup = some d ∧ readBig 4 body = some (Adler.digest d,rest) := by
  obtain ⟨⟨_,tail⟩,read,_⟩ := Option.bind_eq_some_iff.mp hit
  rw [Zlib.read,Header.read_bytes ok,Option.bind_eq_bind,Option.bind_some] at read
  obtain ⟨_,seed,_⟩ := Option.bind_eq_some_iff.mp read
  rw [on] at seed
  obtain ⟨_,word,rfl⟩ := Zlib.seed_iff.mp seed
  cases word with
  | @dict d id eq field =>
    obtain ⟨bound,rfl⟩ := beField_iff.mp field
    exact ⟨_,_,eq,readBig_emit bound _⟩

theorem badHeader (ds : List Bytes) (k : Nat) (bad : Header.read src = none) :
    oracle ds k src = .absent := by
  apply Answer.unique (correct ds k src)
  intro y existsOutput
  rcases possible.mp existsOutput with got|⟨_,_,got⟩ <;> exact headExists got bad

theorem badId (ds : List Bytes) (k : Nat) (ok : m.Valid) (on : m.preset)
    (bad : readBig 4 body = none) : oracle ds k (m.bytes++body) = .absent := by
  have impossible {x : Option Bytes} {y : Bytes} (got : Zlib.decode x k (m.bytes++body) = some y) :
      False := by
    obtain ⟨_,_,_,h⟩ := presetExists ok on got
    rw [bad] at h;contradiction
  apply Answer.unique (correct ds k _)
  intro y existsOutput
  rcases possible.mp existsOutput with got|⟨_,_,got⟩ <;> exact impossible got

theorem unseeded (ds : List Bytes) (k : Nat) (ok : m.Valid) (off : m.preset = false)
    (body : Bytes) :
    oracle ds k (m.bytes++body) = Answer.absent.add (Zlib.decode none k (m.bytes++body)) := by
  have same (d : Bytes) : Zlib.decode (some d) k (m.bytes++body) = Zlib.decode none k (m.bytes++body) := by
    rw [Zlib.decode,Zlib.decode,Preset.bare ok off (some d) none]
  refine Answer.unique (correct _ _ _) (Answer.congruent (Answer.extend Answer.initial _) ?_)
  intro y
  rw [possible]
  simp only [false_or,same]
  exact ⟨Or.inl,fun h => h.elim id (fun ⟨_,_,e⟩ => e)⟩

end Catalogue

end RCompress.Zlib.Preset
