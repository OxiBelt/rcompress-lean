import RCompress.Formats.Brotli.Reference.EarliestFloor

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Example

def special : Bytes := [65,65,65,65]
def hidden : Bytes := [0,0,0,0]

def words : Words :=
  ⟨15 :: List.replicate 27 0, List.replicate 131068 0 ++ special⟩

theorem validWords : words.Valid := by
  refine ⟨by rfl,?_,?_⟩
  · intro v hit
    simp only [words,List.mem_cons,List.mem_replicate] at hit
    rcases hit with rfl|⟨_,rfl⟩ <;> decide
  · change (List.replicate 131068 0 ++ special).length = offset (Words.sizes words.widths) 32
    rw [List.length_append,List.length_replicate]
    decide +kernel

theorem wordBytes : words.put.length = 131100 := by
  rw [Words.put,List.length_append,validWords.1]
  have e : words.data.length = 131072 := validWords.2.2.trans (by decide +kernel)
  rw [e]

theorem populationSize : population words.expand.depths 4 = 32768 := by decide +kernel

theorem rawWord (i : Nat) (cap : i < 32768) :
    words.expand.fetch 4 i = if i = 32767 then special else hidden := by
  have off : words.expand.address 4 i = 4*i := by
    rw [WordList.address,show offset words.expand.depths 4 = 0 by decide +kernel,Nat.zero_add]
  rw [WordList.slice,off]
  have eq : words.expand.data.toList = List.replicate 131068 0 ++ special := by
    rw [Words.expand,List.toList_toArray];rfl
  rw [eq,List.drop_append_of_le_length (by rw [List.length_replicate];omega),List.drop_replicate]
  split
  next e => subst i;rfl
  next other =>
    rw [List.take_append_of_le_length (by rw [List.length_replicate];omega),
      List.take_replicate,Nat.min_eq_left (by omega)]
    rfl

theorem noOtherLength {n : Nat} (lo : 4 ≤ n) (diff : n ≠ 4) :
    population words.expand.depths n = 0 := by
  change population ([0,0,0,0] ++ (words.widths.map UInt8.toNat)) n = _
  rw [population,List.getElem?_append_right (by simp;omega)]
  simp only [words,List.map_cons,List.map_replicate,List.length_cons,List.length_nil]
  rw [show n-(0+1+1+1+1) = n-5+1 by omega,List.getElem?_cons_succ,List.getElem?_replicate]
  split <;> rfl

end Example

end Boundary

end RCompress.Brotli.Singleton
