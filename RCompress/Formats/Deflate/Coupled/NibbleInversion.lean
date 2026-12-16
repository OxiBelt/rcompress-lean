import RCompress.Formats.Deflate.Coupled.NibbleSuccess

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

variable {a : Window} {k : Nat} {out dst : Array UInt8} {bs rest xs : Bytes}

theorem inversion (ok : scanInto a k out bs = some (dst,rest)) :
    ∃ ys front, Spells a ys front ∧ bs = front++rest ∧
      dst.toList = out.toList ++ ys ∧ ys.length ≤ k := by
  induction bs generalizing out k with
  | nil => contradiction
  | cons u us ih =>
    have l : first u < 16 := range _
    have r : second u < 16 := range _
    rw [scanInto] at ok
    split at ok
    next stop =>
      cases ok
      exact ⟨_,_,.stop r,by rw [← stop,join];rfl,by simp,by simp⟩
    next no =>
      have x := undo (a := a) (d := first u) (by omega)
      split at ok
      next last =>
        split at ok
        · contradiction
        next lim =>
          cases ok
          exact ⟨_,_,.last x.1,by rw [x.2,← last,join];rfl,Array.toList_push,by simp;omega⟩
      next more =>
        split at ok
        · contradiction
        next lim =>
          have y := undo (a := a) (d := second u) (by omega)
          obtain ⟨ys,front,parse,h,output,budget⟩ := ih ok
          refine ⟨_,_,.next x.1 y.1 parse,?_,?_,?_⟩
          · simp only [List.cons_append,lane,x.2,y.2,join,h]
          · simp [output]
          · simp only [List.length_cons];omega

theorem scanned :
    scan a k bs = some (xs,rest) ↔
      xs.length ≤ k ∧ ∃ front, Spells a xs front ∧ bs = front ++ rest := by
  constructor
  · intro ok
    obtain ⟨⟨dst,more⟩,hit,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    obtain ⟨ys,front,parse,h,output,budget⟩ := inversion hit
    simp only [List.nil_append] at output
    rw [output]
    exact ⟨budget,front,parse,h⟩
  · rintro ⟨bound,_,h,rfl⟩
    exact successful h bound rest

end RCompress.Deflate.Coupled.Nibble
