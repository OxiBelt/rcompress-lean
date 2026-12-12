import RCompress.Formats.Zstd.GroupStream

namespace RCompress.Experiments.MaxSequences
open Zstd LZ

def source (n : Nat) : Bytes := 0 :: 1 :: List.replicate (3*n) 1

def tokens (n : Nat) : List Token := .lit 0 :: .lit 1 :: List.replicate n (.copy 1 3)

theorem triples (n : Nat) (h : Bytes) : Expands Group.limits (h ++ [1])
    (List.replicate n (.copy 1 3)) (List.replicate (3*n) 1) := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    have copy : Copy [1] 1 [1,1,1] := by
      refine ⟨by decide,by decide,?_⟩
      intro k bound
      have : k = 0 ∨ k = 1 ∨ k = 2 := by simp at bound;omega
      rcases this with rfl | rfl | rfl <;> rfl
    have ok : Step Group.limits (h ++ [1]) (.copy 1 3) [1,1,1] :=
      ⟨by decide,rfl,copy.older h⟩
    have tail := ih (h ++ [1,1,1])
    rw [show (h ++ [1,1,1]) ++ [1] = (h ++ [1]) ++ [1,1,1] by simp] at tail
    rw [Nat.mul_succ,List.replicate_succ]
    simpa [List.replicate_succ] using Expands.cons ok tail

theorem valid (n : Nat) : Expands Group.limits [] (tokens n) (source n) :=
  .cons (first := [0]) (rest := 1 :: List.replicate (3*n) 1) rfl
    (.cons (first := [1]) (rest := List.replicate (3*n) 1) rfl (triples n [0]))

def parser (n : Nat) : Group.Source where
  tokens xs := if xs = source n then tokens n else xs.map Token.lit
  valid xs := by
    split
    next eq => subst xs;exact valid n
    next => exact LZ.literals ..

theorem count (n l : Nat) :
    (Group.groups l (List.replicate n (.copy 1 3))).length = n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,Group.groups,ih]

theorem full (n : Nat) :
    (source n).length = 2+3*n ∧ (Group.sequences (parser n) (source n)).length = n := by
  constructor
  · simp [source];omega
  · simp [Group.sequences,parser,tokens,Group.groups,count]

def frame (enabled : Bool) (n : Nat) :=
  Group.frame (Group.engine (parser n) enabled) 131072 (source n)

theorem maximum (enabled : Bool) :
    decode http 131072 (frame enabled 43690) = some (source 43690) :=
  Group.roundtrip _ _ .rfc (by rw [(full _).1];decide)

end RCompress.Experiments.MaxSequences
