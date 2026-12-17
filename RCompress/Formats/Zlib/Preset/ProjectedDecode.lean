import RCompress.Formats.Zlib.Preset.GuardedRecovery

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

def dispatch (width : Nat) (m : Header) (k : Nat) (body : Bytes) : Option Bucket → Answer
  | none => .absent
  | some b =>
    if (request m k body).demand ≤ b.code then
      Answer.absent.add (cached m.window k body b.representative)
    else fallback width m k body b.members

def decode (width : Nat) (db : Index) (k : Nat) (src : Bytes) : Answer :=
  match Header.read src with
  | none => .absent
  | some (m,r) =>
    if m.preset then
      match readBig 4 r with
      | none => .absent
      | some (i,body) => Project.dispatch width m k body (db i)
    else Answer.absent.add (Zlib.decode none k src)

theorem route (width : Nat) (m : Header) (k : Nat) (body : Bytes) :
    Project.dispatch width m k body = Catalogue.dispatch m k body := by
  funext x
  cases x <;> simp only [Project.dispatch,Catalogue.dispatch,same]

theorem decoderEq (width : Nat) (db : Index) :
    Project.decode width db = Catalogue.decode db := by
  funext k src
  simp only [Project.decode,Catalogue.decode,route]
  rfl

theorem complete (width : Nat) {db : Index} {ds : List Bytes} (ok : ValidIndex ds db)
    (k : Nat) (src : Bytes) :
    (Project.decode width db k src).Exact (Allowed ds k src) := by
  rw [decoderEq];exact exactFile ok k src

theorem allSplits (width : Nat) {db : Index} {ds : List Bytes} (ok : ValidIndex ds db)
    (k : Nat) (parts : List Bytes) :
    Project.decode width db k parts.flatten = Catalogue.packets ds k parts := by
  rw [decoderEq,optimized ok]

end Project

end Catalogue

end RCompress.Zlib.Preset
