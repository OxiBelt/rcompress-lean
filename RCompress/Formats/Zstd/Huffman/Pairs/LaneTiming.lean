import RCompress.Formats.Zstd.Huffman.Pairs.ParallelPairs

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

def stripe (w : Nat) (bs : Bytes) : List Bytes :=
  if w = 0 ∨ bs = [] then [] else bs.take w :: stripe w (bs.drop w)
termination_by bs.length
decreasing_by rw [List.length_drop];have : 0 < bs.length := List.length_pos_iff.mpr (by simp_all);omega

def Schedule (w : Nat) (bs : Bytes) (rows : List Bytes) :=
  rows.flatten = bs ∧ ∀ row ∈ rows, row.length ≤ w

theorem packTight {w : Nat} (pos : 0 < w) (bs : Bytes) :
    Schedule w bs (stripe w bs) ∧ (stripe w bs).length*w < bs.length+w := by
  rw [stripe]
  split
  next h =>
    have empty : bs = [] := h.resolve_left (by omega)
    subst bs
    simp [Schedule,pos]
  next h =>
    have nonempty : 0 < bs.length := List.length_pos_iff.mpr (fun e => h (.inr e))
    obtain ⟨⟨same,cap⟩,short⟩ := packTight pos (bs.drop w)
    rw [List.length_drop] at short
    refine ⟨⟨by rw [List.flatten_cons,same,List.take_append_drop],?_⟩,?_⟩
    · exact List.forall_mem_cons.mpr ⟨by rw [List.length_take];omega,cap⟩
    · rw [List.length_cons,Nat.succ_mul]
      by_cases enough : w ≤ bs.length
      · omega
      · rw [List.drop_eq_nil_of_le (by omega),show stripe w [] = [] by rw [stripe];simp]
        simp [nonempty]
termination_by bs.length
decreasing_by rw [List.length_drop];omega

theorem capacity {w : Nat} {bs : Bytes} {rows : List Bytes} (ok : Schedule w bs rows) :
    bs.length ≤ rows.length*w := by
  rcases ok with ⟨rfl,lim⟩
  induction rows with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp lim
    have := ih tail
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem earliest {w : Nat} {bs : Bytes} {rows : List Bytes}
    (pos : 0 < w) (ok : Schedule w bs rows) : (stripe w bs).length ≤ rows.length := by
  have limit := capacity ok
  have sharp := (packTight pos bs).2
  have less : (stripe w bs).length < rows.length+1 := by
    apply Nat.lt_of_mul_lt_mul_right (a := w)
    rw [Nat.succ_mul]
    omega
  omega

def striped (a : Origin) (w n : Nat) (bs : Bytes) :=
  if check n bs then some (((stripe w bs).flatMap (expand a)).take n).reverse else none

theorem striped_eq (a : Origin) {w : Nat} (pos : 0 < w) (n : Nat) (bs : Bytes) :
    striped a w n bs = readStream (book a).alphabet n bs := by
  rw [← independent_eq,striped,batches,(packTight pos bs).1.1,independent]

theorem exactSchedule {n : Nat} {bs : Bytes} (len : bs.length = size n) :
    (stripe 4 bs).length = concurrent n := by
  obtain ⟨ok,sharp⟩ := packTight (w := 4) (by decide) bs
  have := capacity ok
  unfold concurrent
  omega

end RCompress.Zstd.Huffman.Pairs
