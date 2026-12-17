import RCompress.Formats.Zlib.Preset.CatalogueControls

import RCompress.Formats.Deflate.RepackOne
import RCompress.Algorithms.Credit.SpanStop

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

structure Task where
  tokens : List Token
  trailer : Bytes
  deriving BEq, Repr

/-- Separate the last four octets before parsing. A complete raw word
    must end at this position, including its ignored high bits. -/
def parse (width : Nat) (body : Bytes) : Option Task := do
  let (raw,t) := Repack.reserve 4 body
  if t.length = 4 then
    let ts ← Repack.tokens width raw
    some ⟨ts,t⟩
  else none

def Represents (task : Task) (body : Bytes) :=
  task.trailer.length = 4 ∧ ∃ raw, body = raw ++ task.trailer ∧
    Context.Spells .complete raw task.tokens

variable {width : Nat} {body : Bytes} {task : Task}

theorem exact : parse width body = some task ↔ Represents task body := by
  constructor
  · intro got
    simp only [parse,Option.bind_eq_bind] at got
    split at got
    next len =>
      obtain ⟨ts,ok,eq⟩ := Option.bind_eq_some_iff.mp got
      cases eq
      exact ⟨len,_,(Repack.concat _ _).symm,Repack.tokens_iff.mp ok⟩
    next => contradiction
  · rintro ⟨len,x,rfl,shape⟩
    rw [parse,Repack.cut len]
    simp [len,Repack.tokens_iff.mpr shape]

theorem deterministic (a b : Nat) (body : Bytes) : parse a body = parse b body := by
  apply Option.ext
  intro t
  rw [exact,exact]

theorem unique {p q : Task} (x : Represents p body) (y : Represents q body) : p = q :=
  Option.some.inj (((exact (width := 8)).mpr x).symm.trans ((exact (width := 8)).mpr y))

end Project

end Catalogue

end RCompress.Zlib.Preset
