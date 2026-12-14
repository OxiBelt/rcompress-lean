import RCompress.Formats.Zstd.Sequences

/-!
Invert sequence admission to recover the entire rectangle of feasible
window and dictionary lengths. Keep both readings of the boundary in
one summary. A new rule can change the active coordinate by one byte.
-/
namespace RCompress.Zstd

structure Need where
  seed : Nat := 0
  rfc : Nat := 0
  inclusive : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace Need

def zero : Need := {}

def join (a b : Need) : Need :=
  ⟨max a.seed b.seed, max a.rfc b.rfc, max a.inclusive b.inclusive⟩

def atMatch (p d : Nat) : Need :=
  if d ≤ p then ⟨0,d+1,d⟩ else ⟨d-p,p,p+1⟩

def fixed (n : Nat) : Need := ⟨0,n,n⟩

def floor (a : Need) : WindowRule → Nat
  | .rfc => a.rfc
  | .inclusive => a.inclusive

def both (a : Need) := max a.rfc a.inclusive

def fits (a : Need) (c : Context) : Prop :=
  a.seed ≤ c.dictionary.length ∧ a.floor c.rule ≤ c.window

instance (a : Need) (c : Context) : Decidable (a.fits c) := by
  unfold fits
  infer_instance

def Close (a : Need) := a.rfc ≤ a.inclusive + 1 ∧ a.inclusive ≤ a.rfc + 1

variable {a b : Need} {c : Context} {p d n : Nat}

@[simp] theorem zero_fits : zero.fits c := by
  cases h : c.rule <;> simp [fits,h,floor,zero]

@[simp] theorem fixed_fits : (fixed n).fits c ↔ n ≤ c.window := by
  cases h : c.rule <;> simp [fits,h,floor,fixed]

@[simp] theorem join_fits : (a.join b).fits c ↔ a.fits c ∧ b.fits c := by
  cases h : c.rule <;> simp only [fits,h,floor,join] <;> omega

@[simp] theorem match_fits :
    (atMatch p d).fits c ↔ d ≤ c.dictionary.length + p ∧ c.allowed p d := by
  cases h : c.rule <;> simp only [fits,h,floor,atMatch,Context.allowed] <;>
    split <;> simp only <;> omega

theorem both_match (p d : Nat) : (atMatch p d).both = min p d + 1 := by
  unfold both atMatch
  split <;> simp only <;> omega

theorem both_fits {w : Nat} {xs : Bytes} :
    (∀ rule, a.fits ⟨w,xs,rule⟩) ↔ a.seed ≤ xs.length ∧ a.both ≤ w := by
  constructor
  · intro ok
    have x := ok .rfc
    have y := ok .inclusive
    simp only [fits,floor] at x y
    unfold both
    omega
  · intro ok r
    unfold both at ok
    cases r <;> simp only [fits,floor] <;> omega

theorem Close.join (x : a.Close) (y : b.Close) : (a.join b).Close := by
  unfold Close at *
  simp only [Need.join]
  omega

theorem close_match (p d : Nat) : (atMatch p d).Close := by
  unfold Close atMatch
  split <;> simp only <;> omega

theorem close_fixed (n : Nat) : (fixed n).Close := by
  simp [Close,fixed]

theorem Close.cost (ok : a.Close) (r : WindowRule) : a.both ≤ a.floor r + 1 := by
  unfold Close at ok
  cases r <;> simp only [both,floor] <;> omega

theorem join_assoc (a b c : Need) : (a.join b).join c = a.join (b.join c) := by
  simp [join,Nat.max_assoc]

@[simp] theorem zero_join (a : Need) : zero.join a = a := by simp [join,zero]
@[simp] theorem join_zero (a : Need) : a.join zero = a := by simp [join,zero]

end Need
end RCompress.Zstd
