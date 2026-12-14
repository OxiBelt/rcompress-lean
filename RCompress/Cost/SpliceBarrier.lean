import RCompress.Formats.Deflate.SpliceWrite
import RCompress.Formats.Deflate.Packed

namespace RCompress.Deflate.Splice
open Wire LZ

theorem barrier (pos n m : Nat) :
    let a := Writer.loads (pos%8) (n+m)
    let b := Writer.loads (pos%8) n + Writer.loads ((pos+n)%8) m
    a ≤ b ∧ b ≤ a+1 := by
  simp only [Writer.loads];repeat' first | omega | split

theorem penalty (pos : Nat) (ps : List Piece) :
    let c := Writer.loads (pos%8) (encode pos ps).length
    c ≤ calls pos ps ∧ calls pos ps ≤ c + (ps.length-1) := by
  induction ps generalizing pos with
  | nil => simp [calls,encode,Writer.loads]
  | cons a ps ih =>
    have cmp := barrier pos (a.span pos) (encode (pos+a.span pos) ps).length
    have le := ih (pos+a.span pos)
    simp only [calls,encode,List.length_append,Piece.size,List.length_cons,Nat.add_sub_cancel]
    cases ps with
    | nil => simp [calls,encode]
    | cons p ps =>
      simp only [List.length_cons] at *
      omega

def high := List.replicate 6 (Token.lit 255)

def pile (k : Nat) :=
  Piece.fixed (body fixedLL fixedD []) ::
    List.replicate k (.fixed (body fixedLL fixedD high))

theorem high_cost : (body fixedLL fixedD high).length = 61 := by decide +kernel

theorem blocks (k pos : Nat) (eq : pos%8 = 2) :
    let ps := List.replicate k (Piece.fixed (body fixedLL fixedD high))
    (encode pos ps).length = 64*k ∧ calls pos ps = 2*k := by
  induction k generalizing pos with
  | zero => simp [encode,calls]
  | succ k ih =>
    have next := ih (pos+64) (by omega)
    simp only [List.replicate_succ,encode,List.length_append,Piece.size,calls,
      Piece.span,high_cost,eq,show 61+3 = 64 from rfl,next.1,next.2]
    change 64+64*k = _ ∧ 2+2*k = _
    omega

theorem tight (k : Nat) :
    calls 0 (pile k) = Writer.loads 0 (encode 0 (pile k)).length + k := by
  have next := blocks k 10 (by decide)
  have eq : (body fixedLL fixedD []).length = 7 := by decide +kernel
  simp only [pile,encode,List.length_append,Piece.size,calls,Piece.span,eq,show 7+3 = 10 from rfl,
    next.1,next.2]
  change 1+2*k = Writer.loads 0 (10+64*k)+k
  unfold Writer.loads;split <;> omega

theorem real (k : Nat) :
    Stream .complete 32768 [] (List.replicate (6*k) 255) (pack (encode 0 (pile k))) := by
  have part : Expands limits [] high (List.replicate 6 255) :=
    literals limits [] (List.replicate 6 255)
  have little : Emits .complete 32768 [] (List.replicate 6 255)
      [.fixed (body fixedLL fixedD high)] :=
    ⟨_,.cons (.fixed (body_encoding.mpr ⟨fixed_ready part,rfl⟩)) .nil,part⟩
  have span : Emits .complete 32768 [] (List.replicate (6*k) 255)
      (List.replicate k (Piece.fixed (body fixedLL fixedD high))) := by
    induction k with
    | zero => exact ⟨_,.nil,.nil _⟩
    | succ k ih =>
      rw [Nat.mul_succ,Nat.add_comm,← List.replicate_append_replicate,List.replicate_succ]
      exact little.combine ih
  have empty : Emits .complete 32768 [] [] [.fixed (body fixedLL fixedD [])] :=
    ⟨[],.cons (.fixed (body_encoding.mpr ⟨fixed_ready (.nil []),rfl⟩)) .nil,.nil _⟩
  exact (empty.combine span).stream (by simp)

end RCompress.Deflate.Splice
