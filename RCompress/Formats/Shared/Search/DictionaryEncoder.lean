import RCompress.Formats.Shared.Search.WinningWire

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

namespace Length

open Brotli.Singleton

/-- Stage the parse and index once if several output words will be queried. -/
def readIndex (rule : Policy) (s : Standard) (large : Bool) (raw : Bytes) :=
  (Shared.File.read large raw).map (prepareIndex rule s)

def writeFile (rule : Policy) (s : Standard) (large : Bool) (raw out : Bytes) :=
  if 0 < out.length ∧ out.length ≤ 541 then
    (readIndex rule s large raw).bind (fun ix => ix.write out)
  else none

def Admits (s : Standard) (large : Bool) (raw out wire : Bytes) :=
  ∃ f, Shared.File.WireWord large f raw ∧ Language s large f out wire

variable {rule : Policy} {s : Standard} {large : Bool} {raw out wire : Bytes}
  {ix : Index} {f : Shared.File}

theorem readable : readIndex rule s large raw = some ix ↔
    ∃ f, Shared.File.WireWord large f raw ∧ ix = prepareIndex rule s f := by
  simp only [readIndex,Option.map_eq_some_iff,Shared.File.read_iff,eq_comm (a := ix)]

theorem domain (hit : Language s large f out wire) :
    0 < out.length ∧ out.length ≤ 541 := by
  obtain ⟨_,_,h,pos,_⟩ := hit
  exact ⟨pos,(safe h).2.2.2⟩

theorem used : writeFile rule s large raw out = some wire ↔
    ∃ f, Shared.File.WireWord large f raw ∧
      (prepareIndex rule s f).write out = some wire := by
  constructor
  · intro h
    rw [writeFile] at h
    split at h <;> try contradiction
    obtain ⟨i,r,w⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,word,rfl⟩ := readable.mp r
    exact ⟨_,word,w⟩
  · rintro ⟨f,word,got⟩
    have good := domain (smallest word.1 got).1.1
    rw [writeFile,ite_eq_left good]
    exact Option.bind_eq_some_iff.mpr ⟨_,readable.mpr ⟨_,word,rfl⟩,got⟩

theorem fileDomain (rule : Policy) (s : Standard) (large : Bool) (raw out : Bytes) :
    (writeFile rule s large raw out).isSome ↔ ∃ wire, Admits s large raw out wire := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨wire,h⟩
    obtain ⟨f,word,got⟩ := used.mp h
    exact ⟨wire,f,word,(smallest word.1 got).1.1⟩
  · rintro ⟨v,f,word,hit⟩
    obtain ⟨wire,h⟩ := Option.isSome_iff_exists.mp ((accepts word.1 rule s out).mpr ⟨_,hit⟩)
    exact ⟨wire,used.mpr ⟨_,word,h⟩⟩

theorem fileResult (got : writeFile rule s large raw out = some wire) :
    Admits s large raw out wire ∧ wire.length ≤ 19 ∧
    (∀ other, Admits s large raw out other → wire.length ≤ other.length) ∧
    ∀ k, Shared.decompress s large raw k wire =
      if out.length ≤ k then some out else none := by
  obtain ⟨f,word,win⟩ := used.mp got
  obtain ⟨⟨hit,minimal⟩,bound⟩ := smallest word.1 win
  refine ⟨⟨_,word,hit⟩,bound,?_,result word win⟩
  rintro v ⟨g,other,h⟩
  have eq := Option.some.inj ((Shared.File.read_iff.mpr word).symm.trans
    (Shared.File.read_iff.mpr other))
  subst g
  exact minimal v h

end Length

end RCompress.Shared.Search
