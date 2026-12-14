import RCompress.Formats.Deflate.SpliceParts

namespace RCompress.Deflate.Splice
open Wire

theorem flags (a : Piece) (pos : Nat) (x y : Bool) :
    (a.bits pos x).length = (a.bits pos y).length := by cases a <;> rfl

theorem follows (xs ys : List Piece) (pos : Nat) :
    (encode pos (xs++ys)).length =
      (encode pos xs).length + (encode (pos+(encode pos xs).length) ys).length := by
  induction xs generalizing pos with
  | nil => simp [encode]
  | cons a xs ih =>
    simp only [List.cons_append,encode,List.length_append,ih]
    rw [flags a pos (xs++ys).isEmpty xs.isEmpty,Nat.add_assoc pos,
      Nat.add_assoc]

theorem phase {p q : Nat} (same : p%8 = q%8) (xs : List Piece) :
    encode p xs = encode q xs := by
  induction xs generalizing p q with
  | nil => rfl
  | cons a xs ih =>
    have eq : a.bits p xs.isEmpty = a.bits q xs.isEmpty := by
      cases a with
      | stored =>
        rw [Piece.bits,Piece.bits,show padding (p+3) = padding (q+3) by unfold padding;omega]
      | _ => rfl
    simp only [encode,eq,ih (show (p+(a.bits q xs.isEmpty).length)%8 =
      (q+(a.bits q xs.isEmpty).length)%8 by omega)]

def lead : List Piece → Nat
  | [] => 0
  | .stored _ _::_ => 3
  | .fixed bs::xs | .dynamic bs::xs => 3+bs.length+lead xs

def ceiling (x : Nat) := (x+7)/8
def charge (p : Nat) (xs : List Piece) := ceiling (p+(encode p xs).length)

theorem offset (p q : Nat) (xs : List Piece) :
    charge p xs + ceiling (q+lead xs) = charge q xs + ceiling (p+lead xs) := by
  induction xs generalizing p q with
  | nil => simp [charge,encode,lead,Nat.add_comm]
  | cons a xs ih =>
    cases a with
    | stored gap data =>
      have endAt (n : Nat) :
          (n+(Piece.bits n xs.isEmpty (.stored gap data)).length)%8 = 0 := by
        simp only [Piece.bits,List.length_cons,List.length_append,adjusted,low_length,
          unpack_length,padding]
        omega
      have eq := phase ((endAt p).trans (endAt q).symm) xs
      simp only [charge,encode,List.length_append,lead]
      rw [eq]
      simp only [Piece.bits,List.length_cons,List.length_append,adjusted,low_length,
        unpack_length,padding,ceiling]
      omega
    | fixed bs | dynamic bs =>
      have e := ih (p+(bs.length+3)) (q+(bs.length+3))
      simp only [charge,encode,List.length_append,Piece.bits,List.length_cons,lead] at *
      simp only [ceiling,show bs.length+1+1+1 = bs.length+3 by omega] at e ⊢
      omega

end RCompress.Deflate.Splice
