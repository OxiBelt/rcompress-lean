import RCompress.Formats.Deflate.SpliceMany
import RCompress.Formats.Deflate.SplicePhase

namespace RCompress.Deflate.Splice.Align
open Wire LZ

def endAt (p : Nat) (xs : List Piece) := p+(encode p xs).length

@[simp] theorem empty (p : Nat) : endAt p [] = p := rfl

theorem cons (p : Nat) (a : Piece) (xs : List Piece) :
    endAt p (a::xs) = endAt (p+a.span p) xs := by
  simp only [endAt,encode,List.length_append,Piece.size,Nat.add_assoc]

theorem append (p : Nat) (xs ys : List Piece) :
    endAt p (xs++ys) = endAt (endAt p xs) ys := by
  rw [endAt,follows,← Nat.add_assoc];rfl

theorem move (p : Nat) (xs : List Piece) : p ≤ endAt p xs := Nat.le_add_right ..

/-- A shorter prefix at p can still pay for future alignment
    against the reference prefix at q using at most b saved blocks. -/
def Reach (p q b : Nat) :=
  p ≤ q ∧ ((∃ m, m ≤ b ∧ p+10*m ≤ q ∧ (p+10*m)%8 = q%8) ∨ (p+35 ≤ q ∧ 1 ≤ b))

variable {p q t b c : Nat}

theorem tied (le : p ≤ q) (eq : p%8 = q%8) (b : Nat) : Reach p q b :=
  ⟨le,.inl ⟨0,Nat.zero_le _,by omega,by omega⟩⟩

theorem refl (p : Nat) (b : Nat) : Reach p p b := tied (Nat.le_refl _) rfl b

theorem room (le : p+35 ≤ q) (b : Nat) (some : 1 ≤ b) : Reach p q b :=
  ⟨by omega,.inr ⟨le,some⟩⟩

theorem Reach.chain (left : Reach p q b) (right : Reach q t c) : Reach p t (b+c) := by
  obtain ⟨le,small|large⟩ := left
  · obtain ⟨m,h,l,e⟩ := small
    obtain ⟨hi,next|extra⟩ := right
    · obtain ⟨n,i,j,k⟩ := next
      exact ⟨by omega,.inl ⟨m+n,by omega,by omega,by omega⟩⟩
    · exact room (by omega) _ (by omega)
  · have := right.1;exact room (by omega) _ (by omega)

theorem Reach.shift (ok : Reach p q b) (k : Nat) : Reach (p+k) (q+k) b := by
  obtain ⟨le,small|large⟩ := ok
  · obtain ⟨m,h,l,e⟩ := small
    exact ⟨by omega,.inl ⟨m,h,by omega,by omega⟩⟩
  · exact room (by omega) _ (by omega)

theorem Reach.after (ok : Reach p q b) (xs : List Piece) :
    Reach (endAt p xs) (endAt q xs) b := by
  induction xs generalizing p q with
  | nil => exact ok
  | cons a xs ih =>
    rw [cons,cons]
    apply ih
    cases a with
    | fixed data | dynamic data => exact ok.shift _
    | stored =>
      have := ok.1
      apply tied <;> simp only [Piece.span,padding] <;> omega

end RCompress.Deflate.Splice.Align
