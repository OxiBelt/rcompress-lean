import RCompress.Formats.Zlib.Preset.IdentifierBuckets

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

def evaluate (m : Header) (k : Nat) (body : Bytes) :=
  solve (cached m.window k body)

variable {db : Resolver} {ds : List Bytes} {m : Header} {i k : Nat} {body out : Bytes}

theorem permitted (index : Represents ds db) (ok : m.Valid) (on : m.preset) (fits : i < 2^32) :
    Possible (cached m.window k body) (db i) out ↔ Allowed ds k (word m i body) out := by
  rw [selection ok on fits,Possible]
  constructor
  · rintro ⟨a,h,hit⟩
    obtain ⟨x,mem,key,rfl⟩ := (selected index).mp h
    exact ⟨x,mem,key,(faithful (window ok)).mp hit⟩
  · rintro ⟨x,mem,key,hit⟩
    exact ⟨_,(selected index).mpr ⟨x,mem,key,rfl⟩,(faithful (window ok)).mpr hit⟩

theorem exhaustive (index : Represents ds db) (ok : m.Valid) (on : m.preset)
    (fits : i < 2^32) (k : Nat) (body : Bytes) :
    evaluate m k body (db i) = oracle ds k (word m i body) :=
  Answer.unique (Answer.congruent (solution _ _) (fun _ => permitted index ok on fits))
    (correct _ _ _)

theorem noMatch (index : Represents ds db) (ok : m.Valid) (on : m.preset)
    (fits : i < 2^32) (empty : db i = []) (k : Nat) (body : Bytes) :
    oracle ds k (word m i body) = .absent := by
  rw [←exhaustive index ok on fits,empty];rfl

end Catalogue

end RCompress.Zlib.Preset
