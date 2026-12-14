import RCompress.Cost.MixPair
import RCompress.Cost.CompleteFloor

namespace RCompress.Deflate.Screen
open Wire PrefixCode LZ RCompress.Deflate.Dynamic

def feeAt (b : Books) (t : Token) := (emit b.ll b.dd (some t)).length
def ff (t : Token) := (emit fixedLL fixedD (some t)).length

variable {b : Books} {hdr : Bits} {x : UInt8} {t : Token}

theorem literal (b : Books) (x : UInt8) :
    ff (.lit x) ≤ 9 ∧ feeAt b (.lit x) = width b.literals x.toNat := by
  refine ⟨?_,book_size ..⟩
  change (fixedWord x.toNat).length ≤ 9
  rw [fixedWord,high_length];unfold symbolWidth;repeat' first | omega | split

/-- Charge one literal and eight copies of the *same* arbitrary
    active token to the declaration. The next lemma then mixes
    different tokens without assuming their prices independent. -/
theorem eight (ok : HeaderSpec .complete b hdr) (lit : 0 < width b.literals x.toNat)
    (active : permitted b.ll b.dd (some t)) :
    7+ff (.lit x)+8*ff t ≤ hdr.length+(b.ll.word 256).length+feeAt b (.lit x)+8*feeAt b t := by
  have prior := ok.complete_minimum.2.1
  have e : (b.ll.word 256).length = width b.literals 256 := book_size ..
  have endLive : 0 < width b.literals 256 := by cases ok with | trees _ _ _ _ v => exact v.1
  have bound := (literal b x).1
  rw [(literal b x).2]
  cases t with
  | lit y =>
    have := (literal b y).1
    have pos : 0 < feeAt b (.lit y) := b.ll.progress active
    omega
  | copy d n =>
    obtain ⟨_,_,_,_,a,c⟩ := active
    have left : 0 < width b.literals (lengthSymbol n) := a
    have right : 0 < width b.distances (Band.find d offsets) := c
    have l : (b.ll.word (lengthSymbol n)).length = width b.literals (lengthSymbol n) :=
      book_size ..
    have r : (b.dd.word (Band.find d offsets)).length = width b.distances (Band.find d offsets) :=
      book_size ..
    have ix : 257 ≤ lengthSymbol n := Nat.le_add_right ..
    have spread : symbolWidth (lengthSymbol n) =
        if 280 ≤ lengthSymbol n then 8 else 7 := by
      unfold symbolWidth;repeat' first | omega | split
    have copy : ff (.copy d n) = symbolWidth (lengthSymbol n) +
        (Band.tailBits lengths n).length + 5 + (Band.tailBits offsets d).length := by
      simp only [ff,emit,List.length_append,fixedLL,fixedWord,fixedD,uniform,high_length]
    rw [copy,spread,feeAt,emit,List.length_append,List.length_append,List.length_append,l,r]
    by_cases both : width b.literals (lengthSymbol n) = 1 ∧ width b.distances (Band.find d offsets) = 1
    · have := pair ok lit x.toNat_lt ix both.1 both.2
      split <;> omega
    split
    next high =>
      by_cases single : width b.literals (lengthSymbol n) = 1 ∨ width b.distances (Band.find d offsets) = 1
      · have mem : 1 ∈ b.literals++b.distances := by
          rcases single with a|c
          · exact List.mem_append_left _ (observed a).1
          · exact List.mem_append_right _ (observed c).1
        have := Island.price ok high left mem;omega
      · omega
    next small => omega

end RCompress.Deflate.Screen
