import RCompress.Formats.Shared.Search.Share.SharedRefinement
import RCompress.Formats.Shared.Search.DictionaryEncoder
import RCompress.Formats.Shared.Search.AllStaticOracle

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

open Length

def read (st : Strategy) (s : Standard) (large : Bool) (bytes : Bytes) :=
  (Shared.File.read large bytes).map (index st s)

def write (st : Strategy) (s : Standard) (large : Bool) (raw out : Bytes) :=
  if 0 < out.length ∧ out.length ≤ 541 then
    (read st s large raw).bind (fun t => t.write out)
  else none

theorem sameFile (st : Strategy) (rule : Policy) (s : Standard)
    (large : Bool) (raw out : Bytes) :
    write st s large raw out = writeFile rule s large raw out := by
  have eq : index st s = prepareIndex rule s := by
    funext f
    exact sameIndex ..
  rw [write,writeFile,read,readIndex,eq]

theorem domain (st : Strategy) (s : Standard) (large : Bool) (raw out : Bytes) :
    (write st s large raw out).isSome ↔ ∃ wire, Admits s large raw out wire := by
  rw [sameFile st fewer,fileDomain]

theorem correct {st : Strategy} {s : Standard} {large : Bool} {raw out payload : Bytes}
    (got : write st s large raw out = some payload) :
    Admits s large raw out payload ∧ payload.length ≤ 19 ∧
    (∀ other, Admits s large raw out other → payload.length ≤ other.length) ∧
    ∀ k, Shared.decompress s large raw k payload =
      if out.length ≤ k then some out else none := by
  rw [sameFile st fewer] at got
  exact fileResult got

theorem oracle {s : Standard} {large : Bool} {raw out : Bytes} {f : Shared.File}
    (st : Strategy) (valid : Shared.File.WireWord large f raw) :
    (write st s large raw out).map List.length = Length.Oracle.best s f out := by
  rw [sameFile st fewer,← Length.Oracle.matchMinimum valid.1 s fewer]
  have eq : writeFile fewer s large raw out = (prepareIndex fewer s f).write out := by
    apply Option.ext
    intro v
    rw [used]
    constructor
    · rintro ⟨g,alt,yes⟩
      have same := Option.some.inj ((Shared.File.read_iff.mpr valid).symm.trans
        (Shared.File.read_iff.mpr alt))
      subst g;exact yes
    · intro h
      exact ⟨_,valid,h⟩
  rw [eq]

end RCompress.Shared.Search.Share
