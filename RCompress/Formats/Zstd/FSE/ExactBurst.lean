import RCompress.Formats.Zstd.FSE.WholeOnes

namespace RCompress.Zstd.FSE.Fields
open Wire

variable {c d : FieldCursor} {x : UInt8}

theorem ones (r : Reservoir) (valid : r.Valid) :
    r.bits = List.replicate r.size true → r.data+1 = 2^r.size := by
  have valueOnes (n : Nat) : value (List.replicate n true)+1 = 2^n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,value,Bool.toNat_true,Nat.pow_succ];omega
  intro h
  have eq := congrArg value h
  rw [Reservoir.bits,value_low valid] at eq
  rw [eq,valueOnes]

theorem required (word : d.word = c.word) (guard : c.rest = x::d.rest)
    (same : c.stream = List.replicate 8 true ++ d.stream) :
    c.word.data+1 = 2^c.word.size ∧ x = 255 := by
  rw [FieldCursor.stream,FieldCursor.stream,word,guard,unpack_cons,
    ← List.append_assoc,← List.append_assoc] at same
  have cut := List.append_cancel_right same
  have equal := congrArg (List.take c.word.bits.length) cut
  have fit : c.word.bits.length ≤ (List.replicate 8 true).length := by
    rw [Reservoir.bits,low_length,List.length_replicate]
    have := c.short;omega
  rw [List.take_left,List.take_append_of_le_length fit,List.take_replicate,
    Nat.min_eq_left (show c.word.bits.length ≤ 8 by simpa using fit)] at equal
  rw [show c.word.bits.length = c.word.size by simp [Reservoir.bits]] at equal
  have reversed : List.replicate 8 true ++ c.word.bits = c.word.bits ++ List.replicate 8 true := by
    rw [equal,List.replicate_append_replicate,List.replicate_append_replicate,Nat.add_comm]
  rw [reversed] at cut
  have v := congrArg value (List.append_cancel_left cut)
  rw [octet_value] at v
  exact ⟨ones _ c.valid equal,UInt8.toNat_inj.mp v⟩

theorem optimal :
    burst c = some d ↔ d.word = c.word ∧ (∃ b, c.rest = b::d.rest) ∧
      c.stream = List.replicate 8 true ++ d.stream := by
  constructor
  · intro hit
    refine ⟨?_,⟨_,(covers hit).2⟩,(covers hit).1⟩
    rw [burst] at hit
    split at hit
    · split at hit
      · contradiction
      · split at hit <;> cases hit;rfl
    · contradiction
  · rintro ⟨word,⟨b,first⟩,same⟩
    obtain ⟨full,rfl⟩ := required word first same
    have eq : ({c with rest := d.rest} : FieldCursor) = d := by cases c;cases d;congr;exact word.symm
    rw [burst,ite_eq_left full,first];exact congrArg some eq

def prior (xs : Bytes) : FieldCursor := ⟨⟨0,2⟩,xs,by unfold Reservoir.Valid;decide,by decide⟩

theorem unchecked :
    scalar 0 (prior [255,0]) = some (0,FieldCursor.begin [255,0]) ∧
    scalar 12 (prior [0]) = some (12,FieldCursor.begin [0]) := by
  constructor <;> rw [scalar] <;> rfl

end RCompress.Zstd.FSE.Fields
