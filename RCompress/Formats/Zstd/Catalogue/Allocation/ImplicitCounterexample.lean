import RCompress.Formats.Zstd.Dict.DictEnvelope
import RCompress.Formats.Zstd.Catalogue.Allocation.FixedDefault
import RCompress.Formats.Zstd.Dict.DictFlat
import RCompress.Formats.Zstd.Catalogue.ValidatedStore

import RCompress.Formats.Zstd.Section

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

def twoLiterals := Dict.frame 0 [Dict.lastBlock [16,65,66,1,0,0,192,2]] false []

def differentDefault : Entry :=
  ⟨0,.formatted ((Dict.Content.mk 65536 ⟨2,4,8⟩ (List.replicate 8 120)).emit Dict.compact)⟩

def contract : Contract := ⟨httpMax,.inclusive,.localUse,fun _ => none⟩

def play (inputs : List Entry) : Option Bytes := do
  let s ← (provision contract inputs).toOption
  Zstd.decode s.settings 5 twoLiterals

theorem counterexample : play [] = some [65,66,66,66,66] ∧
    play [differentDefault] = some [65,66,65,66,65] := by
  decide +kernel

end RCompress.Zstd.Catalogue.Allocation
