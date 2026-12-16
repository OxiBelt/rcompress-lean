import RCompress.Formats.Deflate.Learned.LearnedSymbols

namespace RCompress.Deflate.Learned.Quote
open LZ RCompress.Wire RCompress.Zstd.Huffman.Fields

def nibble (a : Array UInt8) (i : Nat) :=
  let x := (a[i/2]?.getD 0).toNat
  if i%2 = 0 then x%16 else x/16

theorem nibble_eq (a : Array UInt8) (i : Nat) : nibble a i = slice a (4*i) 4 := by
  have := (a[i/2]?.getD 0).toNat_lt
  rw [twoBytes _ _ (by decide),show 4*i/8 = i/2 by omega,half,nibble]
  split
  · rw [show 4*i%8 = 0 by omega];omega
  · rw [show 4*i%8 = 4 by omega];omega

def widths (b : Model) :=
  (List.range 286).map (PrefixCode.width b.books.literals) ++
  (List.range 30).map (Learned.width b.books)

theorem bits (b : Model) : ∀ x ∈ widths b, x < 2^4 := by
  simp only [widths,List.forall_mem_append,List.forall_mem_map,List.mem_range]
  refine ⟨fun i _ => Nat.lt_succ_of_le (lit_width b i),?_⟩
  intro i _
  rw [Learned.width,← Reprice.distance_size]
  exact Nat.lt_succ_of_le (Training.word_limit b.books.right _)

def nibbles (b : Model) := slabOf 4 (widths b)

theorem bytes (b : Model) : (nibbles b).size = 158 := by
  simp [nibbles,slabBytes,widths]

theorem left (b : Model) {i : Nat} (ok : i < 286) :
    nibble (nibbles b) i = PrefixCode.width b.books.literals i := by
  rw [nibbles,nibble_eq,access (by decide) (bits b) (i := i) (by simp [widths];omega),
    widths,List.getElem?_append_left (by simpa using ok),List.getElem?_map,List.getElem?_range ok]
  rfl

theorem right (b : Model) {j : Nat} (ok : j < 30) :
    nibble (nibbles b) (286+j) = Learned.width b.books j := by
  rw [nibbles,nibble_eq,access (by decide) (bits b) (i := 286+j) (by simp [widths];omega),
    widths,List.getElem?_append_right (by simp),List.length_map,List.length_range,
    Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_range ok]
  rfl

def price (a : Array UInt8) : Token → Nat
  | .lit u => nibble a u.toNat
  | .copy d n =>
    let l := Arithmetic.length n
    let p := Arithmetic.distance d
    combine (reserve (nibble a (257+l.symbol)) l.width)
      (reserve (nibble a (286+p.symbol)) p.width)

theorem agrees (b : Model) {t : Token} (ok : permitted fixedLL fixedD (some t)) :
    price (nibbles b) t = read (make b) t := by
  cases t with
  | lit u => rw [price,left b (by have := u.toNat_lt;omega),literal]
  | copy d n =>
    obtain ⟨lo,hi,pos,cap,_⟩ := ok
    rw [copy b pos cap lo hi,price,Arithmetic.length_eq lo hi,Arithmetic.distance_eq pos cap]
    have ll : lengthSymbol n < 286 := Nat.lt_succ_of_le (length_range lo hi).2
    have dd : symbol d < 30 := distance_range pos cap
    change combine (reserve (nibble _ (lengthSymbol n)) _)
      (reserve (nibble _ (286+symbol d)) _) = _
    rw [left b ll,right b dd]
    simp only [lengthPrice,distancePrice,Arithmetic.Cell,table pos cap]

end RCompress.Deflate.Learned.Quote
