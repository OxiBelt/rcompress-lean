import RCompress.Formats.Deflate.DetachPieces

namespace RCompress.Deflate.Detach
open LZ

def load (a : Array UInt8) (b d n : Nat) :=
  let start := a.size-(d-b)
  (a.extract start (start+n)).toList

theorem loaded (a : Array UInt8) (b d n : Nat) :
    load a b d n = leading a.toList b d n := by
  simp only [load,Array.toList_extract,List.extract_eq_take_drop,Nat.add_sub_cancel_left,
    leading,Array.length_toList]

def edit (dict : Array UInt8) (early : Bytes) (b : Nat) : Token → List Token
  | .lit x => [.lit x]
  | .copy d n =>
    if d ≤ b then [.copy d n] else
      let left := n-borrowed b d n
      let second := if 3 ≤ left then [.copy d left] else (early.take left).map Token.lit
      (load dict b d n).map Token.lit ++ second

theorem piece {h x : Bytes} {t : Token} (ok : Step limits h t x) : Expands limits h [t] x := by
  simpa only [List.append_nil] using Expands.cons ok (Expands.nil _)

variable {g x : Bytes} {d n : Nat} {dict : Array UInt8}

theorem stays (ok : Step limits (dict.toList++g) (.copy d n) x)
    (use : g.length < d) (enough : 3 ≤ n-borrowed g.length d n) :
    let e := borrowed g.length d n
    Step limits (g++x.take e) (.copy d (n-e)) (x.drop e) := by
  intro e
  have shape : Range limits d n := ok.1
  have len : x.length = n := ok.2.1
  have rem := split ok.2.2 e
  rw [List.append_assoc] at rem
  refine ⟨⟨shape.1,by omega,enough,Nat.le_trans (Nat.sub_le ..) shape.2.2.2⟩,?_,localCopy rem ?_⟩
  · rw [List.length_drop,len]
  · rw [List.length_append,List.length_take,len]
    unfold e borrowed at *;omega

theorem correct {t : Token} (ok : Step limits (dict.toList++g) t x) (later : Bytes) :
    Expands limits g (edit dict ((g++x++later).take 2) g.length t) x := by
  cases t with
  | lit b => exact piece (t := .lit b) ok
  | copy d n =>
    have len : x.length = n := ok.2.1
    rw [edit];split
    next fit => exact piece ⟨ok.1,len,localCopy ok.2.2 fit⟩
    next gt =>
      have use := Nat.lt_of_not_ge gt
      dsimp only
      rw [loaded,head ok.2.2 len use,expands_append]
      refine ⟨_,_,literals ..,?_,(List.take_append_drop ..).symm⟩
      split
      next yes => exact piece (stays ok use yes)
      next no =>
        rw [List.take_take,Nat.min_eq_left (by omega : n-borrowed g.length d n ≤ 2),
          ← tail_start ok.2.2 len use later]
        exact literals ..

end RCompress.Deflate.Detach
