import RCompress.Algorithms.AdlerFold

namespace RCompress.Adler

structure WordPair where
  a : UInt32
  b : UInt32
  deriving Repr, BEq

def narrow (x : Pair) := WordPair.mk (UInt32.ofNat x.a) (UInt32.ofNat x.b)

def lowHigh (x : UInt32) : UInt32 := (x &&& (65535 : UInt32)) + 15*(x >>> (16 : UInt32))

theorem lowHigh_eq (x : UInt32) : (lowHigh x).toNat = fold16 x.toNat := by
  rw [lowHigh,UInt32.toNat_add,UInt32.toNat_and,UInt32.toNat_mul,UInt32.toNat_shiftRight]
  have a : (65535 : UInt32).toNat = 2^16-1 := by decide
  have b : (15 : UInt32).toNat = 15 := by decide
  have c : (16 : UInt32).toNat%32 = 16 := by decide
  rw [a,b,c,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  have := x.toNat_lt
  unfold fold16
  omega

def minusP (x : UInt32) := if x < 65521 then x else x-65521

theorem minusP_eq (x : UInt32) : (minusP x).toNat = adjust x.toNat := by
  have eq : (65521 : UInt32).toNat = modulus := by decide
  simp only [minusP,UInt32.lt_iff_toNat_lt,adjust,eq]
  split
  next => rfl
  next =>
    rw [UInt32.toNat_sub,eq]
    have := x.toNat_lt
    unfold modulus at *
    omega

def endWord (twice : Bool) (x : UInt32) :=
  let y := lowHigh x
  (minusP (if twice then lowHigh y else y)).toNat

def endPair (twice : Bool) (x : WordPair) : Pair :=
  ⟨endWord twice x.a,endWord twice x.b⟩

theorem shortWord {x : Nat} (lt : x < 2^26) :
    endWord false (UInt32.ofNat x) = x%modulus := by
  simp only [endWord,Bool.false_eq_true,↓reduceIte,minusP_eq,lowHigh_eq,UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : x < 2^32),once lt]

theorem longWord {x : Nat} (lt : x < 2^32) :
    endWord true (UInt32.ofNat x) = x%modulus := by
  simp only [endWord,↓reduceIte,minusP_eq,lowHigh_eq,UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt lt,folded lt]

def madd (x y : WordPair) (count moment : UInt32) :=
  WordPair.mk (x.a+count*y.a) (x.b+count*y.b+moment*y.a)

theorem madd_eq (x y : Pair) (q w : Nat) :
    madd (narrow x) (narrow y) (UInt32.ofNat (q+1)) (UInt32.ofNat w) =
      narrow (advance x y q w) := by
  simp only [madd,narrow,advance,UInt32.ofNat_add,UInt32.ofNat_mul]

end RCompress.Adler
