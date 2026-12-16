import RCompress.Formats.Zstd.Huffman.Reduction.CandidateCount

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def target (n : Nat) := List.replicate n 0 ++ List.replicate 15 1

theorem prepend (b : Bank) (n : Nat) :
    forecast b (target (n+1)) = (forecast b (target n)).bind (advance b 0) := by
  have eq : target (n+1) = 0 :: target n := by
    rw [target,target,List.replicate_succ,List.cons_append]
  have long : 2 ≤ (target n).length := by simp [target]
  rw [eq]
  generalize target n = ws at *
  rcases ws with _ | ⟨_,(_|⟨_,_⟩)⟩
  · contradiction
  · contradiction
  rw [forecast]
  rfl

def extend (b : Bank) (s : Option Cursor) : Nat → List (Option Cursor)
  | 0 => []
  | 1 => [s]
  | n+2 => s :: extend b (s.bind (advance b 0)) (n+1)

theorem extend_succ (b : Bank) (s : Option Cursor) (n : Nat) :
    extend b s (n+1) = s :: extend b (s.bind (advance b 0)) n := by
  cases n <;> rfl

def sweep (b : Bank) := extend b (forecast b (target 0)) 241

theorem extend_size (b : Bank) (s : Option Cursor) (n : Nat) :
    (extend b s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [extend_succ,List.length_cons,ih]

theorem extend_at (b : Bank) (k : Nat) {i n : Nat} (lt : i < n) :
    (extend b (forecast b (target k)) n)[i]? = some (forecast b (target (k+i))) := by
  induction n generalizing i k with
  | zero => contradiction
  | succ n ih =>
    cases i with
    | zero => rw [extend_succ];rfl
    | succ i =>
      rw [extend_succ,List.getElem?_cons_succ,← prepend,ih _ (by omega)]
      rw [show k+1+i = k+(i+1) by omega]

theorem sweep_at (b : Bank) (a : Pairs.Origin) :
    (sweep b)[a.val]? = some (forecast b (Pairs.weights a)) := by
  rw [sweep,extend_at _ _ a.isLt,Nat.zero_add]
  rfl

end RCompress.Zstd.Huffman.Reduction
