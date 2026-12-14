import RCompress.Formats.Container.FooterTail
import RCompress.Cost.BackwardField

namespace RCompress.Container.Footer
open Wire

/-- Consume the two reversed integers, verify the type, then
    recover the original forward length field in reverse. -/
def backward (bs : Bytes) : Option (Footer × Nat) := do
  let (ptr,m,next) ← Varint.field.run bs
  let (size,k,10::rest) ← Varint.field.run next | none
  let n := 1+k+m
  let d ← Varint.Tiny.lengthAt n rest
  return (⟨size,ptr⟩,d+n)

variable {f : Footer} {n : Nat} {xs ys : Bytes}

theorem exact : backward xs.reverse = some (f,n) ↔ Suffix f n xs := by
  constructor
  · intro got
    obtain ⟨⟨ptr,m,next⟩,left,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨size,k,rest⟩,right,last⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨b,hb,rfl,eq⟩ := ByteGrammar.run_iff.mp left
    obtain ⟨a,ha,rfl,rfl⟩ := ByteGrammar.run_iff.mp right
    have cap := Varint.bound ha
    have len := Varint.bound hb
    dsimp only at last
    split at last
    next value width tail eqn =>
      cases eqn
      obtain ⟨l,read,done⟩ := Option.bind_eq_some_iff.mp last
      obtain ⟨d,r,ok,rfl,rfl⟩ := (Varint.Tiny.reverse_iff (by omega) (by omega)).mp read
      cases done
      exact from_digits ha hb ok eq
    next => contradiction
  · intro ok
    obtain ⟨a,b,d,r,ha,hb,hd,rfl,eq⟩ := ok.digits
    have cap := Varint.bound ha
    have len := Varint.bound hb
    have seen : Varint.Tiny.lengthAt (1+a.length+b.length) (d.reverse++r) = some d.length :=
      (Varint.Tiny.reverse_iff (by omega) (by omega)).mpr ⟨_,_,hd,rfl,rfl⟩
    simp [backward,eq,ByteGrammar.emit hb,ByteGrammar.emit ha,seen]

theorem unique {g : Footer} {m : Nat} (first : Suffix f n xs)
    (second : Suffix g m xs) : f = g ∧ n = m :=
  Prod.mk.inj (Option.some.inj ((exact.mpr first).symm.trans (exact.mpr second)))

end RCompress.Container.Footer
