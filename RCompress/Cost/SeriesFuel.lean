import RCompress.Formats.Zstd.CollectExact

namespace RCompress.Zstd.Retarget.Archive

/-- A standard frame with a six-byte prefix and three-byte raw
    final block. It regenerates no bytes. -/
def emptyFrame := encodePlain []
def copies (n : Nat) := (List.replicate n emptyFrame).flatten

theorem size_empty : emptyFrame.length = 9 := by decide +kernel

theorem length_copies (n : Nat) : (copies n).length = 9*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold copies at *
    rw [List.replicate_succ,List.flatten_cons,List.length_append,size_empty,ih]
    omega

theorem accepts_copies (n : Nat) : Stream http (copies (n+1)) [] := by
  induction n with
  | zero => simpa [copies,emptyFrame] using encodePlain_http []
  | succ n ih =>
    have eq : copies (n+1+1) = emptyFrame ++ copies (n+1) := by
      rw [copies,List.replicate_succ,List.flatten_cons]; rfl
    rw [eq]
    exact stream_join (encodePlain_http []) ih

/-- Charge just the linked-list lengths passed to the old block
    parser as fuel. The outer file length is common to both. -/
def repeated : Nat → Nat
  | 0 => 0
  | n+1 => repeated n + (3+(copies n).length)

theorem quadratic (n : Nat) :
    2*repeated n + 3*n = 9*n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeated,length_copies,Nat.mul_succ (9*(n+1)) n,Nat.mul_succ 9 n,Nat.add_mul]
    omega

theorem improvement (n : Nat) (atLeast : 3 ≤ n) :
    (copies n).length < repeated n := by
  have := quadratic n
  have := Nat.mul_le_mul_left (9*n) atLeast
  rw [length_copies]
  omega

end RCompress.Zstd.Retarget.Archive
