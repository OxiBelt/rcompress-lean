import RCompress.Formats.Zstd.Reverse.DeferredCatalog
import RCompress.Formats.Zstd.Reverse.DemandAlphabet

namespace RCompress.Zstd.Backward.Deferred.Catalog
open LZ

def count (d : Nat) :=
  d*4 + d*((d-1)*8) + d*((d-1)*((d-2)*32)) + 1

theorem sizes : flags2.length = 4 ∧ flags3.length = 8 ∧ flags5.length = 32 :=
  ⟨rfl,rfl,rfl⟩

theorem one (ds : List Nat) : (first ds).length = ds.length*4 := by
  apply Backward.Alphabet.cardinal
  intro a _
  rw [aa,List.length_map,sizes.1]

theorem two (ds : List Nat) : (second ds).length = ds.length*((ds.length-1)*8) := by
  apply Backward.Alphabet.cardinal
  intro a hit
  rw [← List.length_erase_of_mem hit]
  apply Backward.Alphabet.cardinal
  intro b _
  rw [ab,List.length_map,sizes.2.1]

theorem three (ds : List Nat) :
    (third ds).length = ds.length*((ds.length-1)*((ds.length-2)*32)) := by
  apply Backward.Alphabet.cardinal
  intro a hit
  rw [show ds.length-2 = ds.length-1-1 by omega,← List.length_erase_of_mem hit]
  apply Backward.Alphabet.cardinal
  intro b live
  rw [← List.length_erase_of_mem live]
  apply Backward.Alphabet.cardinal
  intro c _
  rw [abc,List.length_map,sizes.2.2]

theorem cardinal (ds : List Nat) : (all ds).length = count ds.length := by
  rw [all,List.length_cons,List.length_append,List.length_append,one,two,three,count]

theorem entries (cap : Nat) : (all (LZ.through cap)).length = count cap := by
  rw [cardinal,LZ.through,List.length_range']

end RCompress.Zstd.Backward.Deferred.Catalog
