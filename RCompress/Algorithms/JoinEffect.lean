import RCompress.Formats.Deflate.AlignJoin

namespace RCompress.Deflate.Splice.Align
open Wire

/-- The first position whose following bits are discarded on
    alignment. Absent for a run of entropy blocks. -/
def pivot (n : Nat) : List Piece → Option Nat
  | [] => none
  | .stored _ _::_ => some (n+3)
  | a::xs => pivot (n+a.span n) xs

theorem translate (p q n : Nat) (xs : List Piece) :
    match pivot n xs with
    | none => endAt (p+n) xs + q = endAt (q+n) xs + p
    | some d => endAt (p+n) xs + 8*ceiling (q+d) =
        endAt (q+n) xs + 8*ceiling (p+d) := by
  induction xs generalizing n with
  | nil => simp [pivot];omega
  | cons a xs ih =>
    cases a with
    | fixed data | dynamic data =>
      rw [pivot,cons,cons,Piece.span,Piece.span,Piece.span,Nat.add_assoc,Nat.add_assoc]
      · exact ih _
      · simp
    | stored gap data =>
      have index (t : Nat) :
          t+n+(Piece.stored gap data).span (t+n) = 8*ceiling (t+(n+3))+32+8*data.length := by
        rw [Piece.span,ceiling,padding];omega
      rw [pivot,cons,cons,index,index]
      have eq : encode (8*ceiling (p+(n+3))+32+8*data.length) xs =
          encode (8*ceiling (q+(n+3))+32+8*data.length) xs := phase (by omega) _
      simp only [endAt,eq];omega

structure Feature where
  bits : Nat
  reset : Option Nat
  weight : Nat
  deriving Repr, BEq

def prepare (x : Chunk) : Feature :=
  ⟨position x.data,pivot 0 x.data,x.weight⟩

def Feature.stop (x : Feature) (p : Nat) := match x.reset with
  | none => p+x.bits
  | some d => x.bits + 8*(ceiling (p+d) - ceiling d)

theorem stop_eq (x : Chunk) (p : Nat) : (prepare x).stop p = endAt p x.data := by
  have eq := translate p 0 0 x.data
  simp only [Nat.add_zero,Nat.zero_add] at eq
  rw [Feature.stop,prepare,position,end_eq]
  dsimp only
  cases e : pivot 0 x.data with
  | none =>
    rw [e] at eq
    dsimp only at eq ⊢
    omega
  | some d =>
    rw [e] at eq
    dsimp only at eq ⊢
    have mono : ceiling d ≤ ceiling (p+d) := by unfold ceiling;omega
    omega

end RCompress.Deflate.Splice.Align
