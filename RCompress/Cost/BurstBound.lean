import RCompress.Formats.Zstd.FSE.ExactBurst

namespace RCompress.Zstd.FSE.Fields
open Wire

variable {c d : FieldCursor} {m x w n : Nat} {bits : Bits}

theorem stops (ok : ZeroRun n bits) : false ∈ bits := by
  induction ok with
  | @last x _ lo field =>
    obtain ⟨_,rfl⟩ := field_iff.mp field
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl|rfl|rfl <;> decide
  | next _ _ ih => exact List.mem_append_right _ ih

/-- Even a negative check for an FF byte sees a byte in the
    consumed prefix whenever the zero run ultimately succeeds. -/
theorem looked (full : c.word.data+1 = 2^c.word.size)
    (hit : skip 0 c = some (x,d)) : d.rest.length < c.rest.length := by
  rw [skip_eq] at hit
  obtain ⟨_,a,word,eq,_⟩ := scalar_sound hit
  have len := congrArg List.length eq
  rw [FieldCursor.stream,repeated c.short full] at eq
  simp only [FieldCursor.stream,Reservoir.bits,low_length,List.length_append,unpack_length] at len
  apply Nat.lt_of_not_ge
  intro no
  have short : a.length ≤ (List.replicate c.word.size true).length := by rw [List.length_replicate];omega
  have same := congrArg (List.take a.length) eq
  rw [List.take_left,List.take_append_of_le_length short,List.take_replicate] at same
  have inWord := stops word
  rw [← same] at inWord;simp at inWord

theorem early (okay : c.read n = some (x,d)) (small : n ≤ w) :
    c.word.size + 8*Reservoir.needed n c.word.size ≤ w+7 ∧
    d.rest <:+ c.rest ∧ c.rest.length-d.rest.length ≤ (w+7)/8 := by
  have len := FieldCursor.tight okay
  rw [FieldCursor.tail okay,List.length_drop]
  exact ⟨by omega,List.drop_suffix ..,by omega⟩

theorem width {l : Nat} (lo : 1 ≤ l) (mass : m ≤ 2^l) : (m+1).log2 ≤ l := by
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt (by omega : m+1 ≠ 0)).mpr
  have big : 2 ≤ 2^l := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  rw [Nat.pow_succ];omega

inductive Path (width : Nat) : FieldCursor → FieldCursor → Prop where
  | request {n x : Nat} {c d : FieldCursor} : n ≤ width → FieldCursor.read c n = some (x,d) → Path width c d
  | skipByte {c d : FieldCursor} : burst c = some d → Path width c d
  | join {c d e : FieldCursor} : Path width c d → Path width d e → Path width c e

theorem Path.suffix (ok : Path w c d) : d.rest <:+ c.rest := by
  induction ok with
  | request small hit => exact (early hit small).2.1
  | skipByte hit => exact ⟨[255],(covers hit).2.symm⟩
  | join _ _ a b => exact b.trans a

theorem Path.bound (low : 1 ≤ w) (mass : m ≤ 2^w) (hit : Fields.bound (m+1) c = some (x,d)) :
    Path w c d := by
  obtain ⟨⟨v,r⟩,first,tail⟩ := Option.bind_eq_some_iff.mp hit
  have begin := Path.request (width low mass) first
  dsimp only at tail;split at tail
  · cases tail;exact begin
  · obtain ⟨⟨_,_⟩,tag,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq;exact .join begin (.request low tag)

end RCompress.Zstd.FSE.Fields
