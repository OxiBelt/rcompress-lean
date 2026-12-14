import RCompress.Core.BitPrefix
import RCompress.Formats.Deflate.PadWire

namespace RCompress.Deflate.Splice.Patch
open Wire Align

def flag (pos : Nat) : List Piece → Nat
  | [] => pos
  | a::ps => if ps.isEmpty then pos else flag (pos+a.span pos) ps

variable {xs : List Piece} {ts : List LZ.Token}

theorem span {a : Piece} (ok : Spells .complete a ts) (p : Nat) : 10 ≤ a.span p := by
  cases ok with
  | stored =>
    rw [Piece.span];omega
  | fixed body =>
    have h := Dynamic.bodyFloor body
    rw [show (fixedLL.word 256).length = 7 from rfl] at h
    rw [Piece.span];omega
  | dynamic tree code =>
    have h := Dynamic.full_floor tree code
    rw [Piece.span,List.length_append];omega

theorem split (p : Nat) (ok : Parts .complete xs ts) (live : xs ≠ []) :
    ∃ front tail : Bits, p+front.length = flag p xs ∧
      encode p xs = front ++ true::tail ∧ before p xs = front ++ false::tail ∧
      9 ≤ tail.length := by
  induction ok generalizing p with
  | nil => contradiction
  | @cons a ps ts us one _ ih =>
    cases ps with
    | nil =>
      have size := span one p
      have eq : ∃ bs, a.bits p true = true::bs ∧ a.bits p false = false::bs :=
        by cases a <;> exact ⟨_,rfl,rfl⟩
      obtain ⟨bs,x,y⟩ := eq
      have len := a.size p true
      rw [x,List.length_cons] at len
      exact ⟨[],bs,rfl,by simp [encode,x],by simp [before,y],by omega⟩
    | cons b ps =>
      obtain ⟨front,tail,pos,wire,desc,len⟩ := ih (p+a.span p) (by simp)
      refine ⟨a.bits p false++front,tail,?_,?_,?_,len⟩
      · simp only [List.length_append,Piece.size,flag,List.isEmpty_cons,Bool.false_eq_true,
          ↓reduceIte,← Nat.add_assoc]
        exact pos
      · simp only [encode,List.isEmpty_cons,Piece.size,List.append_assoc] at wire ⊢
        rw [wire]
      · rw [before,desc,List.append_assoc]

variable {w : Nat} {left history msg : Bytes} {s : LZ.Credit.Span}

structure Located (left : Bytes) (xs : List Piece) (h : Bits) : Prop where
  original : unpack left = encode 0 xs ++ h
  padding : h.length = Wire.padding (endAt 0 xs)
  bit : (unpack left)[flag 0 xs]? = some true
  earlier : flag 0 xs / 8 < endAt 0 xs / 8
  opened : unpack (Wire.reset left (flag 0 xs)) = before 0 xs ++ h

theorem located (ok : Accept .complete w history left xs s msg) :
    Located left xs (Pad.trailing left xs) := by
  obtain ⟨_,_,layout,_,_⟩ := ok.source
  obtain ⟨len,orig⟩ := Pad.locate ok
  obtain ⟨a,b,idx,eq,op,le⟩ := split 0 layout.tokens layout.nonempty
  rw [Nat.zero_add] at idx
  refine ⟨orig,len,?_,?_,?_⟩
  · rw [orig,eq,List.append_assoc,← idx,List.getElem?_append_right
      (Nat.le_refl _),Nat.sub_self];rfl
  · rw [endAt,eq,List.length_append,List.length_cons];omega
  · rw [← idx,op,List.append_assoc]
    apply clearedBit
    rw [orig,eq,List.append_assoc];rfl

end RCompress.Deflate.Splice.Patch
