import RCompress.Formats.Brotli.Reference.DictionaryBlock

namespace RCompress.Brotli.Singleton
open Wire Encode

open Shared

def Choice.raw (c : Choice) (n size : Nat) :=
  c.window.wire ++ (Uniform.finalHeader size ++ c.payload n)
def Choice.write (c : Choice) (n size : Nat) := pack (c.raw n size)
def encode (file : Shared.File) (n id size : Nat) :=
  (choose (address file id)).write n size

variable {s : Standard} {large : Bool} {file : Shared.File} {n id : Nat} {out : Bytes}
  {c : Choice} {k : Nat}

theorem spec (hit : SourceHit s large file n id out) (ok : c.Valid (address file id))
    (pos : 0 < out.length) :
    Stream s.context (file.compile s) true (c.write n out.length) out := by
  have header := window_read ok.1 []
  rw [List.append_nil] at header
  have small := (safe hit).2.2.2
  refine ⟨_,_,_,_,accept_of_run header,
    .last (.block (Uniform.final_ok pos (by omega)) (.commands (dictionaryBlock hit ok pos))),
    ?_,unpack_pack _⟩
  simp [History.put]

theorem roundtrip (hit : SourceHit s large file n id out) (pos : 0 < out.length)
    (budget : out.length ≤ k) :
    Shared.decompress s large file.put k (encode file n id out.length) = some out := by
  rw [Shared.via_file s hit.valid]
  exact Brotli.decode_iff.mpr ⟨budget,spec hit (covered hit).1 pos⟩

theorem exactBudget {dictionary : Bytes} (hit : SourceHit s large file n id out)
    (word : Shared.File.WireWord large file dictionary) (pos : 0 < out.length) :
    Shared.decompress s large dictionary k (encode file n id out.length) =
      if out.length ≤ k then some out else none := by
  have stream := spec hit (covered hit).1 pos
  split
  next enough => exact Shared.decompress_iff.mpr ⟨enough,file,word,stream⟩
  next no =>
    cases h : Shared.decompress s large dictionary k (encode file n id out.length) with
    | none => rfl
    | some x =>
      obtain ⟨le,w⟩ := Shared.decompress_iff.mp h
      have a := Shared.decompress_iff.mpr
        ⟨show x.length ≤ k+out.length by omega,w⟩
      have b := (Shared.decompress_iff (s := s) (xs := encode file n id out.length)).mpr
        ⟨show out.length ≤ k+out.length by omega,file,word,stream⟩
      have eq := Option.some.inj (a.symm.trans b)
      subst x
      contradiction

end RCompress.Brotli.Singleton
