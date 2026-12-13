import RCompress.Formats.Zlib.FlagAliases

namespace RCompress.Zlib.Opening.Direct
open Wire

def select (b : UInt8) : Option Header :=
  let e := lookup (key b)
  if lt : e < 8 then (Header.read [lead ⟨e,lt⟩,b]).map Prod.fst else none

theorem flags_fit {h : Header} (ok : h.Valid) : h.flags < 256 := by
  have := ok.2.1
  have := ok.2.2.1
  unfold Header.flags;cases h.preset <;> simp <;> omega

theorem select_ok {b : UInt8} {h : Header} :
    select b = some h ↔ h.Valid ∧ UInt8.ofNat h.flags = b := by
  rw [select]
  constructor
  · intro hit
    split at hit
    next =>
      obtain ⟨⟨hdr,tail⟩,read,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨ok,same⟩ := Header.read_iff.mp read
      simp only [Header.bytes,List.cons_append,List.nil_append,List.cons.injEq] at same
      exact ⟨ok,same.2.1.symm⟩
    next => contradiction
  · rintro ⟨valid,rfl⟩
    let e : Fin 8 := ⟨h.info,by have := valid.1;omega⟩
    have yes : accepts e (UInt8.ofNat h.flags) := by
      rw [accepts,lead_ok,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (flags_fit valid)]
      exact valid.2.2.2
    have eq := (lookup_eq _).trans ((answer _ _).mpr yes)
    have fit : lookup (key (UInt8.ofNat h.flags)) < 8 := by rw [eq];exact e.isLt
    rw [dite_eq_left fit]
    have keyEq : (⟨lookup (key (UInt8.ofNat h.flags)),fit⟩ : Fin 8) = e :=
      Fin.ext eq
    rw [keyEq]
    have hit : Header.read [lead e,UInt8.ofNat h.flags] = some (h,[]) :=
      Header.read_iff.mpr ⟨valid,rfl⟩
    rw [hit];rfl

def stream (h : Header) (preset out : Bytes) :=
  let entries := if h.preset then some preset else none
  h.bytes ++ dictID entries ++ Deflate.store out ++ big 4 (Adler.checksum out)

theorem stream_ok {h : Header} (valid : h.Valid) (preset out : Bytes) :
    Stream (some preset) out (stream h preset out) := by
  unfold stream
  have seed : Seed (some preset) h.preset (if h.preset then preset else [])
      (dictID (if h.preset then some preset else none)) := by
    cases h.preset with
    | false => exact .bare
    | true =>
      change Seed _ true preset (big 4 (Adler.checksum preset))
      rw [Adler.checksum_eq]
      exact .dict rfl (beField_iff.mpr ⟨Adler.digest_bound _,rfl⟩)
  rw [Adler.checksum_eq]
  exact .data valid seed (Deflate.store_valid ..) (beField_iff.mpr ⟨Adler.digest_bound _,rfl⟩)

end RCompress.Zlib.Opening.Direct
