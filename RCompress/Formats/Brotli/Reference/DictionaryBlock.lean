import RCompress.Formats.Brotli.Reference.CommandTail

namespace RCompress.Brotli.Singleton
open Wire Encode

open Shared

def Choice.payload (c : Choice) (n : Nat) := c.books n ++ c.data n

variable {s : Standard} {large : Bool} {file : Shared.File} {n id : Nat} {out : Bytes}
  {c : Choice}

theorem action (hit : SourceHit s large file n id out) (c : Choice) :
    CopySpec (environment s.context (file.compile s) c.window) {}
      (c.ref (address file id) n) (({} : History).put out) := by
  obtain ⟨ds,ordered,ok⟩ := hit.lookup
  apply CopySpec.transformed (ds := ds) (out := out)
  · simp [History.available,environment,Shared.File.compile,Choice.ref,address]
    omega
  · exact hit.low
  · exact hit.high
  · exact ordered
  · simpa [Choice.ref,History.available,environment,Shared.File.compile,address,
      show file.lz.length+1+id-file.lz.length-1 = id by omega] using ok

theorem dictionaryBlock (hit : SourceHit s large file n id out)
    (ok : c.Valid (address file id)) (pos : 0 < out.length) :
    Compressed (environment s.context (file.compile s) c.window) {} out.length
      (({} : History).put out) (c.payload n) := by
  have lo := hit.low
  have hi := hit.high
  have cmd : (One.q n).Valid := One.valid (by omega) (by omega)
  let e := environment s.context (file.compile s) c.window
  let final := ({} : History).put out
  have size : final.bytes.size = out.length := by simp [final,History.put]
  have endOf : Body e (c.tables n) {} final (out.length-(final.bytes.size-0)) final [] := by
    rw [size,Nat.sub_zero,Nat.sub_self];exact .endBlock rfl
  have h := Body.command pos (step e ok cmd pos)
    (show 0 < n from by omega) (action hit c) (by simp [History.put]) endOf
  rw [List.append_nil] at h
  exact ⟨_,_,_,_,header ok cmd,h,rfl⟩

end RCompress.Brotli.Singleton
