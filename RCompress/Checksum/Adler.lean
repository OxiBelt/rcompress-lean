import RCompress.Spec.LZ

/-!
Adler-32 over mathematical naturals. The specification reduces both
sums after each byte. The batch evaluator can postpone both reductions.
-/
namespace RCompress.Adler

def modulus := 65521

structure Pair where
  a : Nat
  b : Nat
  deriving Repr, BEq, DecidableEq

def start : Pair := ⟨1,0⟩
def zero : Pair := ⟨0,0⟩

def reduce (s : Pair) : Pair := ⟨s.a % modulus,s.b % modulus⟩

def add (s : Pair) (x : UInt8) : Pair :=
  let a := s.a + x.toNat
  ⟨a,s.b+a⟩

def step (s : Pair) (x : UInt8) : Pair :=
  let a := (s.a + x.toNat) % modulus
  ⟨a,(s.b+a) % modulus⟩

def run (s : Pair) (xs : Bytes) : Pair := xs.foldl step s
def raw (s : Pair) (xs : Bytes) : Pair := xs.foldl add s

def value (s : Pair) : Nat := 65536*s.b+s.a
def digest (xs : Bytes) := value (run start xs)

theorem add_reduced (s : Pair) (x : UInt8) : reduce (add s x) = step (reduce s) x := by
  simp [reduce,add,step,Nat.mod_add_mod,Nat.add_mod_mod]

theorem defer (s : Pair) (xs : Bytes) : reduce (raw s xs) = run (reduce s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact (ih (add s x)).trans (by rw [add_reduced];rfl)

theorem run_append (s : Pair) (xs ys : Bytes) : run s (xs ++ ys) = run (run s xs) ys :=
  List.foldl_append

theorem raw_append (s : Pair) (xs ys : Bytes) : raw s (xs ++ ys) = raw (raw s xs) ys :=
  List.foldl_append

/-- The fold of the right chunk starts at zero. The cross term charges
    the first sum from the left once per byte on the right. -/
def combine (left right : Pair) (n : Nat) : Pair :=
  ⟨left.a+right.a,left.b+right.b+n*left.a⟩

theorem combine_add (s t : Pair) (n : Nat) (x : UInt8) :
    combine s (add t x) (n+1) = add (combine s t n) x := by
  simp only [combine,add,Nat.succ_mul]
  congr 1 <;> omega

theorem raw_from (s t : Pair) (xs : Bytes) (n : Nat) :
    combine s (raw t xs) (n + xs.length) = raw (combine s t n) xs := by
  induction xs generalizing n t with
  | nil => simp [raw]
  | cons x xs ih =>
    rw [List.length_cons,show n + (xs.length+1) = n+1+xs.length by omega]
    change combine s (raw (add t x) xs) _ = raw (add (combine s t n) x) xs
    rw [ih,combine_add]

theorem combine_raw (s : Pair) (xs : Bytes) : raw s xs = combine s (raw zero xs) xs.length := by
  simpa [combine,zero] using (raw_from s zero xs 0).symm

theorem combine_reduced (s t : Pair) (n : Nat) :
    reduce (combine (reduce s) (reduce t) n) = reduce (combine s t n) := by
  simp only [reduce,combine,Nat.add_mod_mod,Nat.mod_add_mod]
  have e : (s.b % modulus + t.b % modulus + n*(s.a%modulus)) % modulus =
      (s.b+t.b+n*s.a) % modulus := by
    rw [← Nat.add_mod_mod, Nat.mul_mod_mod,Nat.add_mod_mod,
      ← Nat.mod_add_mod (s.b % modulus + t.b % modulus)]
    simp [Nat.add_mod_mod,Nat.mod_add_mod]
  rw [e]

theorem parallel (xs ys : Bytes) :
    run start (xs ++ ys) = reduce (combine (run start xs) (run zero ys) ys.length) := by
  have h (xs : Bytes) : reduce (raw start xs) = run start xs := defer start xs
  have z (xs : Bytes) : reduce (raw zero xs) = run zero xs := defer zero xs
  rw [← h,raw_append,combine_raw (raw start xs),← h,← z,combine_reduced]

/-- A batch accumulator for chunks supplied by a caller. -/
def batches (s : Pair) (chunks : List Bytes) :=
  chunks.foldl (fun acc xs => reduce (raw acc xs)) s

theorem batch_correct (chunks : List Bytes) (s : Pair) :
    batches (reduce s) chunks = run (reduce s) chunks.flatten := by
  induction chunks generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons,run_append,← defer]
    unfold batches
    rw [List.foldl_cons]
    have red (t : Pair) : reduce (raw (reduce t) x) = reduce (raw t x) := by
      rw [defer,defer t]
      simp [reduce]
    rw [red]
    exact ih _

theorem digest_bound (xs : Bytes) : digest xs < 2^32 := by
  have e : reduce (raw start xs) = run start xs := defer start xs
  rw [digest,← e]
  simp only [value,reduce,modulus]
  omega

/-- Twice the worst unreduced second sum, avoiding division and
    truncation in the polynomial invariant. -/
def boundB (s : Pair) (n : Nat) :=
  2*s.b + 2*n*s.a + 255*n*(n+1)

theorem raw_bound (s : Pair) (xs : Bytes) :
    (raw s xs).a ≤ s.a + 255*xs.length ∧
    2*(raw s xs).b ≤ boundB s xs.length := by
  induction xs generalizing s with
  | nil => simp [raw,boundB]
  | cons x xs ih =>
    have v : x.toNat < 256 := x.toNat_lt
    have bx := Nat.mul_le_mul_left xs.length (show x.toNat ≤ 255 by omega)
    rw [Nat.mul_comm xs.length 255] at bx
    obtain ⟨a,b⟩ := ih (add s x)
    change (raw (add s x) xs).a ≤ _ ∧ 2*(raw (add s x) xs).b ≤ _
    simp only [add,boundB,List.length_cons] at a b ⊢
    rw [Nat.mul_assoc, Nat.mul_add xs.length] at b
    rw [Nat.mul_assoc 2,Nat.add_mul xs.length 1 s.a,Nat.mul_add 255 xs.length 1,
      Nat.mul_one,Nat.add_mul (255*xs.length) 255, Nat.mul_add (255*xs.length) (xs.length+1) 1,
      Nat.mul_one,Nat.one_mul]
    omega

theorem safe32 {xs : Bytes} (n : xs.length ≤ 5552) (s : Pair) :
    (raw (reduce s) xs).a < 2^32 ∧ (raw (reduce s) xs).b < 2^32 := by
  obtain ⟨a,b⟩ := raw_bound (reduce s) xs
  simp only [boundB,reduce,modulus] at a b ⊢
  have sum := Nat.mul_le_mul (Nat.mul_le_mul_left 2 n)
    (show s.a % 65521 ≤ 65520 by omega)
  have weight := Nat.mul_le_mul (Nat.mul_le_mul_left 255 n) (Nat.add_le_add_right n 1)
  omega

end RCompress.Adler
