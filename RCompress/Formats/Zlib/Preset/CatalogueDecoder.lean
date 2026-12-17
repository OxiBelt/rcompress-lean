import RCompress.Formats.Zlib.Preset.MessageEnvelope

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

/-- Complete-file API. An index miss means no matching preset. -/
def decode (db : Index) (k : Nat) (src : Bytes) : Answer :=
  match Header.read src with
  | none => .absent
  | some (m,r) =>
    if m.preset then
      match readBig 4 r with
      | none => .absent
      | some (i,body) => dispatch m k body (db i)
    else Answer.absent.add (Zlib.decode none k src)

variable {ds : List Bytes} {db : Index} {k : Nat} {src : Bytes}

theorem full (index : ValidIndex ds db) (k : Nat) (src : Bytes) :
    decode db k src = oracle ds k src := by
  rw [decode]
  cases h : Header.read src with
  | none => exact (badHeader ds k h).symm
  | some pair =>
    obtain ⟨m,r⟩ := pair
    obtain ⟨good,rfl⟩ := Header.read_iff.mp h
    cases on : m.preset with
    | false =>
      simp only [on,Bool.false_eq_true,↓reduceIte]
      exact (unseeded ds k good on r).symm
    | true =>
      simp only [on,↓reduceIte]
      cases ident : readBig 4 r with
      | none => exact (badId ds k good on ident).symm
      | some fields =>
        obtain ⟨i,body⟩ := fields
        obtain ⟨fits,rfl⟩ := readBig_iff.mp ident
        exact decision index good on fits k body

theorem exactFile (index : ValidIndex ds db) (k : Nat) (src : Bytes) :
    (decode db k src).Exact (Allowed ds k src) := by
  rw [full index];exact correct ..

theorem classify (ds : List Bytes) (k : Nat) (src : Bytes) :
    (decode (Catalogue.compile ds) k src).Exact (Allowed ds k src) :=
  exactFile (index ds) k src

theorem singleton (d : Bytes) (k : Nat) (src : Bytes) :
    decode (Catalogue.compile [d]) k src = Answer.absent.add (Zlib.decode (some d) k src) := by
  rw [full (index _),single]

end Catalogue

end RCompress.Zlib.Preset
