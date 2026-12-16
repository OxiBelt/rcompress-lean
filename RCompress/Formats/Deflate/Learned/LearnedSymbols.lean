import RCompress.Formats.Deflate.Learned.LearnedPacked

namespace RCompress.Deflate.Learned.Quote
open LZ RCompress.Wire RCompress.Zstd.Huffman.Fields

def lenExtra (i : Nat) := if i = 28 then 0 else i/4-1

theorem lenExtra_eq {n : Nat} (lo : 3 ≤ n) (hi : n ≤ 258) :
    lenExtra (Band.find n lengths) = (Band.selected lengths n).width := by
  have widths : lengths.zipIdx.all (fun x => decide (x.1.width = lenExtra x.2)) := by
    decide +kernel
  obtain ⟨v,idx,_⟩ := Band.locate lengths_valid lo (by omega)
  rw [Band.selected_at idx]
  exact Eq.symm (of_decide_eq_true
    (List.all_eq_true.mp widths (v,Band.find n lengths) (List.mem_zipIdx_iff_getElem?.mpr idx)))

def lengthEntry (b : Model) (i : Nat) :=
  reserve (PrefixCode.width b.books.literals (257+i)) (lenExtra i)

def fields (b : Model) :=
  (List.range 29).map (lengthEntry b) ++ (List.range 30).map (distancePrice b)

theorem room (b : Model) : ∀ x ∈ fields b, x < 2^5 := by
  simp only [fields,List.forall_mem_append,List.forall_mem_map,List.mem_range]
  constructor
  · intro i hi
    have := lit_width b (257+i)
    unfold lengthEntry reserve lenExtra
    split
    · omega
    · split <;> omega
  · intro i hi
    have := dist_width b hi
    omega

structure Symbols where
  literal : Array UInt8
  paired : Array UInt8

def bySymbol (b : Model) : Symbols :=
  ⟨slabOf 4 (make b).literal.toList,slabOf 5 (fields b)⟩

theorem extent (b : Model) :
    (bySymbol b).literal.size = 128 ∧ (bySymbol b).paired.size = 37 := by
  simp [bySymbol,slabBytes,fields,(sizes b).1]

def Symbols.lookup (a : Symbols) : Token → Nat
  | .lit u => slice a.literal (4*u.toNat) 4
  | .copy d n => combine (slice a.paired (5*(Arithmetic.length n).symbol) 5)
      (slice a.paired (5*(29+(Arithmetic.distance d).symbol)) 5)

theorem equivalent (b : Model) {t : Token} (ok : permitted fixedLL fixedD (some t)) :
    (bySymbol b).lookup t = read (make b) t := by
  cases t with
  | lit u => exact same b ok
  | copy d n =>
    obtain ⟨lo,hi,pos,cap,_⟩ := ok
    have small : Band.find n lengths < 29 := Band.find_lt lengths_valid lo (by omega)
    have off : Band.find d offsets < 30 := distance_range pos cap
    have sz : (fields b).length = 59 := by simp [fields]
    rw [copy b pos cap lo hi,Symbols.lookup,Arithmetic.length_eq lo hi,Arithmetic.distance_eq pos cap]
    simp only [Arithmetic.Cell,bySymbol]
    rw [access (by decide) (room b) (show Band.find n lengths < (fields b).length by omega),
      access (by decide) (room b) (show 29+Band.find d offsets < (fields b).length by omega)]
    rw [fields,List.getElem?_append_left (by simpa using small),
      List.getElem?_append_right (by simp)]
    simp only [List.length_map,List.length_range,Nat.add_sub_cancel_left,List.getElem?_map,
      List.getElem?_range small,List.getElem?_range off,Option.map_some,Option.getD_some,
      lengthEntry,lenExtra_eq lo hi]
    rfl

end RCompress.Deflate.Learned.Quote
