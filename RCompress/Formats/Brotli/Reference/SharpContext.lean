import RCompress.Formats.Brotli.Reference.ContextFloor
import RCompress.Formats.Brotli.Reference.ActualFiles

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Example

open Boundary.Context

def mapped (cut : Bool) : Shared.File :=
  let f := data cut
  ⟨f.lz,f.tables.words,f.tables.recipes,f.tables.map.pairs,some (0 :: List.replicate 63 63)⟩

theorem mappedValid (cut large : Bool) : (mapped cut).Valid large := by
  have h := fileValid cut large
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  have v := Bindings.resolved h.2.2.2
  have pos : (mapped cut).tables.words.length + (mapped cut).tables.recipes.length ≠ 0 := by
    change 1 + _ ≠ 0;omega
  rw [Bindings.Valid,ite_eq_right pos]
  exact ⟨v.1,v.2.1,v.2.2.1,by cases cut <;> decide +kernel⟩

theorem mappedZero (cut : Bool) : Context.trim (mapped cut) 0 = data cut := by
  rfl

theorem mappedSize (cut : Bool) :
    (mapped cut).put.length = (if cut then exclusiveSize else firstSize)+64 := by
  rw [billPut (mappedValid cut false) 0,mappedZero,exactFile]
  rfl

theorem sharpReach (s : Standard) (large : Bool) :
    Beyond s large (mapped false) 4 finalID special ∧ (mapped false).put.length = 2229312 := by
  constructor
  · rw [← beyond (mappedValid false large),mappedZero]
    exact distant ..
  · exact mappedSize false

theorem sharpUnique (s : Standard) (large : Bool) :
    Required s large (mapped true) 4 finalID wanted ∧ (mapped true).put.length = 2230081 := by
  constructor
  · rw [← Context.required (mappedValid true large),mappedZero]
    exact need ..
  · exact mappedSize true

theorem exactMapped (s : Standard) (cut large : Bool) (k : Nat) :
    Shared.decompress s large (mapped cut).put k (late cut) =
      if (outcome cut).length ≤ k then some (outcome cut) else none := by
  have h : SourceHit s large (mapped cut) 4 finalID (outcome cut) := by
    rw [← hit (mappedValid cut large),mappedZero]
    exact (distant ..).toSourceHit
  have e : encode (mapped cut) 4 finalID (outcome cut).length = late cut := lateWire cut
  rw [← e]
  exact exactBudget h (Shared.File.read_iff.mp (Shared.File.roundtrip h.valid))
    (by cases cut <;> decide)

end Example

end Boundary

end RCompress.Brotli.Singleton
