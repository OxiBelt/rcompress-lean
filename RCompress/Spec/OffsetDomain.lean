import RCompress.Formats.Zstd.Codes

namespace RCompress.Zstd.Seq
open Wire

/-- Credit for one decoded offset is bounded by the actual entropy
    payload even if its symbol came from an external table. -/
theorem offsetRoom {s : States} {bits rest : Bits} {q : Sequence}
    (hit : readExtras s bits = some (q,rest)) :
    s.off+rest.length ≤ bits.length ∧ q.offset < 2^(s.off+1) := by
  rw [readExtras] at hit
  obtain ⟨⟨x,a⟩,field,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨fit,rfl⟩ := Wire.readHigh_iff.mp field
  obtain ⟨⟨_,b⟩,matchSize,after⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨_,_⟩,literalSize,done⟩ := Option.bind_eq_some_iff.mp after
  cases done
  obtain ⟨_,_,_,rfl⟩ := (readBand_iff match_valid).mp matchSize
  obtain ⟨_,_,_,rfl⟩ := (readBand_iff lit_valid).mp literalSize
  rw [Nat.pow_succ]
  simp only [List.length_append,Wire.high_length];omega

theorem representable (n : Nat) :
    readExtras ⟨0,n,0⟩ (Wire.high n 0) = some (⟨0,2^n,3⟩,[]) := by
  have read := Wire.readHigh_emit (show 0 < 2^n from Nat.two_pow_pos n) []
  rw [List.append_nil] at read
  rw [readExtras];simp only [read,Option.bind_eq_bind,Option.bind_some,Nat.add_zero]
  rfl

end RCompress.Zstd.Seq
