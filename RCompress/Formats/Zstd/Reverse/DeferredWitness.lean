import RCompress.Formats.Zstd.Reverse.DeferredFold

namespace RCompress.Zstd.Backward.Deferred.Pattern
open LZ

def mark (d : Nat) (p : Bool) (xs : List Token) :=
  if p then .lit 0 :: .copy d 3 :: xs else .copy d 3 :: xs

def trailing (d : Nat) (last : Bool) :=
  if last then [] else mark d true []

def single (d : Nat) (p last : Bool) := mark d p (trailing d last)

def witness : Pattern → List Token
  | .nil => []
  | .one a x t => single a x t
  | .two a b x y t => mark a x (single b y t)
  | .three a b c x y z t f =>
    let tail := single c z t
    mark a x (mark b y (if f then mark a false tail else tail))

theorem mark_eq (d : Nat) (p : Bool) (xs : List Token) :
    scan (mark d p xs) = if p then lit (copy d (scan xs)) else copy d (scan xs) := by
  cases p <;> rfl

theorem single_eq (d : Nat) (p last : Bool) : scan (single d p last) = one d p last := by
  cases p <;> cases last <;> simp [single,trailing,mark_eq,copy,lit,show scan [] = nil by rfl]

theorem pair_eq {a b : Nat} (ne : a ≠ b) (x y last : Bool) :
    scan (mark a x (single b y last)) = two a b x y last := by
  rw [mark_eq,single_eq]
  cases x <;> simp [copy,lit,ne]

theorem realize {s : Pattern} (ok : s.Valid) : scan s.witness = s := by
  cases s with
  | nil => rfl
  | one => exact single_eq ..
  | two a b x y t => exact pair_eq (by simpa [Valid,targets] using ok) x y t
  | three a b c x y z t f =>
    have ⟨ab,ac,bc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := by simp [Valid,targets] at ok;grind
    cases f <;> cases x <;> cases y <;>
      simp [witness,mark_eq,single_eq,copy,lit,ab,ac,bc,Ne.symm ab]

theorem enough (s : Pattern) : s.witness.length ≤ 9 := by
  have add (d : Nat) (p : Bool) (xs : List Token) : (mark d p xs).length ≤ xs.length+2 := by
    cases p <;> simp [mark]
  have one (d : Nat) (p t : Bool) : (single d p t).length ≤ 4 := by
    cases p <;> cases t <;> simp [single,trailing,mark]
  cases s with
  | nil => decide
  | one a x t => exact Nat.le_trans (one a x t) (by decide)
  | two a b x y t =>
    rw [witness]
    have := add a x (single b y t)
    have := one b y t
    omega
  | three a b c x y z t f =>
    let ys := if f then mark a false (single c z t) else single c z t
    have tail : ys.length ≤ 5 := by
      have := one c z t
      unfold ys
      split <;> simp [mark] <;> omega
    have := add b y ys
    have := add a x (mark b y ys)
    change (mark a x (mark b y ys)).length ≤ 9
    omega

end RCompress.Zstd.Backward.Deferred.Pattern
