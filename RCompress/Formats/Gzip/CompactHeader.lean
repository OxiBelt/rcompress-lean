import RCompress.Formats.Gzip.SmallBase

namespace RCompress.Gzip.Skip.Compact
open Wire

def remainingFields := (extraField.seq (stringField 3)).seq (stringField 4)
def complete := (leader.seq remainingFields).seq (Relay.localize (fun x : Info => trailer x.crc))
def scanner := complete.scanner ()

theorem pair (x : Info) (xs : Bytes) :
    remainingFields.read x xs =
      ((extra (x.flags.toNat.testBit 2) x.crc).bind (fun a =>
        (text (x.flags.toNat.testBit 3) a).bind (text (x.flags.toNat.testBit 4))) |>.read xs).map
        (fun (c,r) => ({x with crc := c},r)) := by
  rw [remainingFields,Relay.read_seq,Relay.read_seq,extra_eq,Scanner.read_bind]
  cases (extra (x.flags.toNat.testBit 2) x.crc).read xs with
  | none => rfl
  | some v =>
    obtain ⟨a,r⟩ := v
    simp only [Option.map_some,Option.bind_some,field_eq,Scanner.read_bind]
    cases (text (x.flags.toNat.testBit 3) a).read r with
    | none => rfl
    | some u => cases u;rfl

theorem equivalent (xs : Bytes) : scanner.read xs = Skip.scanner.read xs := by
  have first : leader.read () = base.read := by
    funext xs;apply Option.ext
    rintro ⟨x,r⟩;exact leader_ok
  change complete.read () xs = _
  rw [complete,Relay.read_seq,Relay.read_seq,first,Skip.scanner,core,
    Scanner.read_bind,Scanner.read_bind]
  cases base.read xs with
  | none => rfl
  | some v =>
    obtain ⟨x,r⟩ := v
    simp only [Option.bind_some,pair]
    let a := (extra (x.flags.toNat.testBit 2) x.crc).bind (fun t =>
      (text (x.flags.toNat.testBit 3) t).bind (text (x.flags.toNat.testBit 4)))
    cases state : a.read r with
    | none => rfl
    | some u =>
      obtain ⟨y,k⟩ := u
      exact Relay.local_read _ _ _

theorem exact {xs rest : Bytes} : scanner.read xs = some ((),rest) ↔
    ∃ h : Header, h.Valid ∧ xs = h.bytes++rest := by
  rw [equivalent,Skip.exact]

end RCompress.Gzip.Skip.Compact
