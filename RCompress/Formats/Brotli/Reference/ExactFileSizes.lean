import RCompress.Formats.Brotli.Reference.ThresholdTables

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Example

def data (cut : Bool) : Shared.File := ⟨List.replicate 2097241 0,tables cut⟩
def finalID := 534773759

theorem lz (cut : Bool) : (data cut).lz.length = 2097241 := List.length_replicate

theorem fileValid (cut large : Bool) : (data cut).Valid large := by
  refine ⟨?_,tableValid cut⟩
  rw [lz]
  cases large <;> decide +kernel

theorem wire (cut large : Bool) :
    Shared.File.WireWord large (data cut) (data cut).put :=
  Shared.File.read_iff.mp (Shared.File.roundtrip (fileValid cut large))

theorem chargedBindings (cut : Bool) : bindingCost (tables cut) = 130 := by
  rw [mapCharge (by cases cut <;> decide +kernel)]
  change 1+(List.replicate 63 _ ++ [_]).length*2+1 = 130
  rw [List.length_append,List.length_replicate,List.length_singleton]

theorem chargedTables (cut : Bool) :
    (tables cut).put.length = 2+131100+(if cut then 1538 else 769)+130 := by
  have w : wordCost (tables cut) = 131100 := by
    change ([words].flatMap Words.put).length = _
    rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,wordBytes]
  have r : recipeCost (tables cut) = if cut then 1538 else 769 := by
    cases cut <;>
      simp only [recipeCost,tables,Bool.false_eq_true,↓reduceIte,List.flatMap_cons,
        List.flatMap_nil,List.length_append,List.length_nil,recipeLength]
  have total := chargedBindings cut
  rw [Shared.Tables.put,List.length_append,List.length_append,
    ByteGrammar.putList,ByteGrammar.putList,List.length_cons,List.length_cons]
  unfold wordCost at w
  unfold recipeCost at r
  unfold bindingCost at total
  omega

theorem exactFile (cut : Bool) :
    (data cut).put.length = if cut then exclusiveSize else firstSize := by
  have length := needsFour (k := (data cut).lz.length)
    (by rw [lz];decide) (by rw [lz];decide)
  rw [Shared.File.put,Shared.File.writeWith,List.length_append,List.length_append,
    List.length_append,length,lz]
  change 2+(4+(2097241+(tables cut).put.length)) = _
  rw [chargedTables];cases cut <;> rfl

theorem firstWide (cut : Bool) : address (data cut) finalID = ordinaryMax+1 := by
  rw [address,lz];rfl

end Example

end Boundary

end RCompress.Brotli.Singleton
