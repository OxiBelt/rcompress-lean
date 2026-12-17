import RCompress.Formats.Zlib.Preset.UniversalReplacement

namespace RCompress.Zlib.Preset
open Wire LZ

/-- The bytes following the two header octets when FDICT is set. -/
def envelope (d raw out : Bytes) :=
  big 4 (Adler.digest d) ++ raw ++ big 4 (Adler.digest out)

variable {m : Header} {d e raw body out : Bytes} {k : Nat}

theorem size (d raw out : Bytes) : (envelope d raw out).length = raw.length+8 := by
  simp only [envelope,List.length_append,big_length];omega

theorem injective {x y : Bytes} (eq : envelope d x out = envelope e y out) :
    Adler.digest d = Adler.digest e ∧ x = y := by
  have front : big 4 (Adler.digest d) ++ x = big 4 (Adler.digest e) ++ y :=
    List.append_cancel_right eq
  have z := congrArg (readBig 4) front
  rw [readBig_emit (Adler.digest_bound d),readBig_emit (Adler.digest_bound e)] at z
  exact Prod.mk.inj (Option.some.inj z)

theorem window (good : m.Valid) : m.window ≤ 32768 :=
  Nat.pow_le_pow_right (by decide) (show 8+m.info ≤ 15 by have h := good.1;omega)

theorem unwrap (good : m.Valid) (on : m.preset) :
    Stream (some d) out (m.bytes ++ body) ↔
      ∃ raw, body = envelope d raw out ∧ Deflate.Stream .complete m.window d out raw := by
  constructor
  · intro ok
    generalize eq : m.bytes ++ body = file at ok
    cases ok with
    | @data h frontBytes history payload sum valid seed raw check =>
      simp only [List.append_assoc] at eq
      have same := congrArg Header.read eq
      rw [Header.read_bytes good,Header.read_bytes valid] at same
      obtain ⟨rfl,joined⟩ := Prod.mk.inj (Option.some.inj same)
      rw [on] at seed
      cases seed with
      | dict attached word =>
        cases attached
        obtain ⟨_,rfl⟩ := beField_iff.mp word
        obtain ⟨_,rfl⟩ := beField_iff.mp check
        exact ⟨payload,by simpa only [envelope,List.append_assoc] using joined,raw⟩
  · rintro ⟨r,rfl,valid⟩
    have seed : Seed (some d) m.preset d (big 4 (Adler.digest d)) := by
      rw [on]
      exact .dict rfl (beField_iff.mpr ⟨Adler.digest_bound d,rfl⟩)
    have file := Stream.data good seed valid (beField_iff.mpr ⟨Adler.digest_bound out,rfl⟩)
    simpa only [envelope,List.append_assoc] using file

theorem decode (good : m.Valid) (on : m.preset) :
    Zlib.decode (some d) k (m.bytes ++ body) = some out ↔
      out.length ≤ k ∧ ∃ raw, body = envelope d raw out ∧ Deflate.Stream .complete m.window d out raw :=
  (Zlib.decode_iff).trans (and_congr_right fun _ => unwrap good on)

end RCompress.Zlib.Preset
