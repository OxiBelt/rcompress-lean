import RCompress.Formats.Gzip.HeaderMinimum

namespace RCompress.Numbering

variable {α : Type}

def lanes (a : Numbering α) : (n : Nat) → Numbering (Fin n → α)
  | 0 =>
    { count := 1
      positive := by decide
      rank := fun _ => 0
      unrank := fun _ => Fin.elim0
      bound := by intro;exact Nat.zero_lt_succ _
      decode := fun _ => funext (fun i => Fin.elim0 i)
      encode := by intro i h;omega }
  | n+1 =>
    (a.pair (a.lanes n)).transform
      (fun p => Fin.cases p.1 p.2)
      (fun f => (f 0,fun i => f i.succ))
      (by intro f;funext i;induction i using Fin.cases <;> rfl)
      (by intro p;cases p;rfl)

theorem count_lanes (a : Numbering α) (n : Nat) : (a.lanes n).count = a.count^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (a.lanes n).count * a.count = _
    rw [ih,Nat.pow_succ]

theorem lane_rank (a : Numbering α) {n : Nat} (xs : Fin (n+1) → α) :
    (a.lanes (n+1)).rank xs = a.rank (xs 0) + a.count * (a.lanes n).rank (fun i => xs i.succ) :=
  rfl

theorem ordered_minimum (a : Numbering α) {n k : Nat} (f : (Fin n → α) → Nat)
    (sep : ∀ x y, f x = f y → x = y) (size : ∀ x, f x < k) : a.count^n ≤ k := by
  rw [← count_lanes]
  exact (a.lanes n).minimum f sep k size

end RCompress.Numbering

namespace RCompress.Numbering
variable {α : Type}

def width (a : Numbering α) (n : Nat) :=
  if a.count^n ≤ 1 then 0 else (a.count^n-1).log2 + 1

theorem width_iff (a : Numbering α) (n b : Nat) : a.width n ≤ b ↔ a.count^n ≤ 2^b := by
  unfold width
  split
  next small =>
    exact iff_of_true (Nat.zero_le _) (Nat.le_trans small (Nat.two_pow_pos _))
  next large =>
    have ne : a.count^n - 1 ≠ 0 := by omega
    have h := Nat.log2_lt ne (k := b)
    omega

theorem fits (a : Numbering α) (n : Nat) : a.count^n ≤ 2^(a.width n) :=
  (a.width_iff ..).mp (Nat.le_refl _)

def encodeLanes (a : Numbering α) {n : Nat} (xs : Fin n → α) : BitVec (a.width n) :=
  BitVec.ofNat _ ((a.lanes n).rank xs)

theorem encoded (a : Numbering α) {n : Nat} (xs : Fin n → α) :
    (a.encodeLanes xs).toNat = (a.lanes n).rank xs := by
  have small := (a.lanes n).bound xs
  rw [count_lanes] at small
  rw [encodeLanes,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (a.fits n))]

theorem bits_required (a : Numbering α) {n k : Nat} (f : (Fin n → α) → BitVec k)
    (sep : ∀ x y, f x = f y → x = y) : a.width n ≤ k :=
  (a.width_iff ..).mpr (ordered_minimum a (fun x => (f x).toNat)
    (fun x y same => sep x y (BitVec.eq_of_toNat_eq same)) (fun x => (f x).isLt))

end RCompress.Numbering

namespace RCompress.Numbering

variable {α : Type}

def digit (a : Numbering α) (id rank : Nat) :=
  rank / a.count^id % a.count

def inspect (a : Numbering α) {n : Nat} (data : BitVec (a.width n)) (i : Fin n) :=
  a.unrank (a.digit i.val data.toNat)

theorem digit_eq (a : Numbering α) {n : Nat} (xs : Fin n → α) (i : Fin n) :
    a.digit i.val ((a.lanes n).rank xs) = a.rank (xs i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [lane_rank]
    induction i using Fin.cases with
    | zero =>
      rw [digit,Fin.val_zero,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (a.bound _)]
    | succ j =>
      rw [digit,Fin.val_succ,Nat.pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ a.positive,Nat.div_eq_of_lt (a.bound _),Nat.zero_add]
      exact ih (fun k => xs k.succ) j

theorem read (a : Numbering α) {n : Nat} (xs : Fin n → α) (i : Fin n) :
    a.inspect (a.encodeLanes xs) i = xs i := by rw [inspect,encoded,digit_eq,decode]

def replace {n : Nat} (xs : Fin n → α) (i : Fin n) (v : α) :=
  fun j => if j = i then v else xs j

theorem updated (a : Numbering α) {n : Nat} (xs : Fin n → α) (i : Fin n) (v : α) :
    (a.lanes n).rank xs + a.count^i.val * a.rank v =
    (a.lanes n).rank (replace xs i v) + a.count^i.val * a.rank (xs i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      have drop : (fun j : Fin n => replace xs 0 v j.succ) = fun j => xs j.succ := by
        funext k;exact ite_eq_right (Fin.succ_ne_zero _)
      rw [lane_rank,lane_rank,drop,Fin.val_zero,Nat.pow_zero,Nat.one_mul,Nat.one_mul,
        show replace xs 0 v 0 = v by simp [replace]]
      omega
    | succ j =>
      have rest : (fun k : Fin n => replace xs j.succ v k.succ) =
          replace (fun k => xs k.succ) j v := by funext k;simp [replace]
      have change := congrArg (a.count * ·) (ih (fun k => xs k.succ) j)
      simp only [Nat.mul_add,← Nat.mul_assoc] at change
      rw [lane_rank,lane_rank,rest,show replace xs j.succ v 0 = xs 0 from ite_eq_right (Ne.symm (Fin.succ_ne_zero _)),
        Fin.val_succ,Nat.pow_succ']
      omega

end RCompress.Numbering

namespace RCompress.Numbering

variable {α : Type}

def patch (a : Numbering α) {n : Nat} (data : BitVec (a.width n)) (i : Fin n) (v : α) :=
  let scale := a.count^i.val
  let old := a.digit i.val data.toNat
  BitVec.ofNat (a.width n) (data.toNat+scale*a.rank v-scale*old)

theorem edit (a : Numbering α) {n : Nat} (xs : Fin n → α) (i : Fin n) (v : α) :
    a.patch (a.encodeLanes xs) i v = a.encodeLanes (replace xs i v) := by
  simp only [patch,encoded,digit_eq]
  rw [updated,Nat.add_sub_cancel]
  rfl

theorem query (a : Numbering α) {n : Nat} (xs : Fin n → α) (i j : Fin n) (v : α) :
    a.inspect (a.patch (a.encodeLanes xs) i v) j = if j = i then v else xs j := by
  rw [edit,read];rfl

end RCompress.Numbering

namespace RCompress.Gzip.Resume.Language.Batch

variable {n : Nat}

def pack (xs : Fin n → Bytes) :=
  codebook.encodeLanes (fun i => store (xs i))

def resumeLane (data : BitVec (codebook.width n)) (i : Fin n) :=
  reader.fromState (.need (unpackCode (codebook.inspect data i)))

theorem resume {xs : Fin n → Bytes} (live : ∀ i, Live (xs i)) (i : Fin n) (ys : Bytes) :
    resumeLane (pack xs) i ys = (readHeader (xs i ++ ys)).map fun v => ((),v.2) := by
  rw [resumeLane,pack,Numbering.read]
  have h := Language.resume (live i) ys
  rwa [thaw,rank,codebook.decode] at h

def Sufficient {k : Nat} (save : (Fin n → Bytes) → BitVec k) :=
  ∀ x y, (∀ i, Live (x i)) → (∀ i, Live (y i)) → save x = save y →
    ∀ i, Equivalent (x i) (y i)

theorem meets : Sufficient (n := n) pack := by
  intro x y lx ly eq i
  have h := congrArg (fun data => codebook.inspect data i) eq
  simp only [pack,Numbering.read] at h
  exact (codes (lx i) (ly i)).mp h

theorem minimum {k : Nat} {save : (Fin n → Bytes) → BitVec k}
    (ok : Sufficient save) : codebook.width n ≤ k := by
  apply codebook.bits_required (n := n) (fun xs => save (fun i => prefixFor (xs i)))
  intro a b eq
  have equal := ok (fun i => prefixFor (a i)) (fun i => prefixFor (b i))
    (fun _ => actual _) (fun _ => actual _) eq
  exact funext fun i => injective (equal i)

end RCompress.Gzip.Resume.Language.Batch

namespace RCompress.Gzip.Resume.Language.Batch
open Wire

/-- Some (some c) waits, some none has completed, none has failed. -/
abbrev Status := Option (Option Code)

def alphabet : Numbering Status := codebook.optional.optional

def state : Status → State
  | none => .reject
  | some none => .accept ()
  | some (some c) => .need (unpackCode c)

def exampleOf : Status → Bytes
  | none => [0]
  | some none => magicWord 0
  | some (some c) => prefixFor c

theorem real (k : Status) : Reaches (exampleOf k) (state k) := by
  rcases k with _|_|x
  · rfl
  · exact Scanner.accepted_iff.mp ((matches_magic 0 0).mpr rfl)
  · exact reach x

theorem distinct {x y : Status} (same : Agrees (state x) (state y)) : x = y := by
  rcases x with _|_|x <;> rcases y with _|_|y
  case some.some.some.some =>
    exact congrArg some (congrArg some (separates same))
  all_goals first
    | rfl
    | exact False.elim (versus _ (unpack_ok _) same)
    | exact False.elim (versus _ (unpack_ok _) (fun t => (same t).symm))
    | have h := same [];simp [state,Ends,Scanner.reject_eq,Scanner.accept_eq] at h

variable {n k : Nat}

theorem status_lower (f : (Fin n → Status) → BitVec k)
    (ok : ∀ a b, f a = f b → ∀ i, Agrees (state (a i)) (state (b i))) :
    alphabet.width n ≤ k :=
  alphabet.bits_required f (fun a b eq => funext (fun i => distinct (ok a b eq i)))

def read (v : BitVec (alphabet.width n)) (i : Fin n) :=
  reader.fromState (state (alphabet.inspect v i))

theorem access (xs : Fin n → Status) (i : Fin n) (tail : Bytes) :
    read (alphabet.encodeLanes xs) i tail =
      (readHeader (exampleOf (xs i) ++ tail)).map (fun p => ((),p.2)) := by
  rw [read,Numbering.read,← equivalent,Scanner.read,Scanner.continuation,real]
  rfl

end RCompress.Gzip.Resume.Language.Batch

namespace RCompress.Gzip.Resume.Language.Batch

theorem at_limit :
    (566291572919328+2)^117 ≤ 2^(49*117+1) ∧
    2^(49*118+1) < 566291572919328^118 := by decide +kernel

variable {α : Type} {a : Numbering α}

set_option exponentiation.threshold 6000 in
theorem extra (low : 566291572919328 ≤ a.count) (hi : a.count ≤ 566291572919328+2)
    {n : Nat} (pos : 0 < n) : 49*n+1 ≤ a.width n ∧ (a.width n = 49*n+1 ↔ n ≤ 117) := by
  have lt : 2^49 < a.count := by omega
  have large : 49*n < a.width n := by
    apply Nat.lt_of_not_ge
    change ¬a.width n ≤ 49*n
    rw [a.width_iff,Nat.pow_mul]
    exact Nat.not_le_of_lt (Nat.pow_lt_pow_left lt (Nat.ne_of_gt pos))
  refine ⟨large,?_⟩
  have join (i j : Nat) : 2^(49*i+1)*(2^49)^j = 2^(49*(i+j)+1) := by
    rw [← Nat.pow_mul,← Nat.pow_add,show 49*i+1+49*j = 49*(i+j)+1 by omega]
  constructor
  · intro eq
    have bound := a.fits n
    rw [eq] at bound
    by_cases yes : n ≤ 117
    · exact yes
    · have first := Nat.lt_of_lt_of_le at_limit.2 (Nat.pow_le_pow_left low 118)
      have more := Nat.mul_lt_mul_of_pos_right first (Nat.pow_pos (n := n-118) (Nat.two_pow_pos 49))
      have rest := Nat.mul_le_mul_left (a.count^118) (Nat.pow_le_pow_left (Nat.le_of_lt lt) (n-118))
      have bad := Nat.lt_of_lt_of_le more rest
      rw [join,← Nat.pow_add,Nat.add_sub_of_le (by omega : 118 ≤ n)] at bad
      exact False.elim (Nat.not_le_of_lt bad bound)
  · intro yes
    refine Nat.le_antisymm ((a.width_iff ..).mpr ?_) large
    have small := Nat.le_trans (Nat.pow_le_pow_left hi 117) at_limit.1
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 117-n) (Nat.two_pow_pos 49))
    rw [join,Nat.add_sub_of_le yes]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt lt) (117-n)))
    rwa [← Nat.pow_add,Nat.add_sub_of_le yes]

theorem live {n : Nat} (pos : 0 < n) :
    codebook.width n = 49*n+1 ↔ n ≤ 117 :=
  (extra (Nat.le_of_eq population.symm) (by rw [population];omega) pos).2

theorem stopped {n : Nat} (pos : 0 < n) :
    alphabet.width n = 49*n+1 ↔ n ≤ 117 := by
  have count : alphabet.count = 566291572919328+2 := by decide +kernel
  exact (extra (Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq count.symm))
    (Nat.le_of_eq count) pos).2

end RCompress.Gzip.Resume.Language.Batch

namespace RCompress.Gzip.Resume.Language.Batch
open Wire

def status : State → Status
  | .accept _ => some none
  | .reject => none
  | .need w => some (some (packCode w))

theorem status_ok {g : State} (ok : Supported g) (xs : Bytes) :
    reader.fromState (state (status g)) xs = reader.fromState g xs := by
  cases g with
  | accept => rfl
  | reject => rfl
  | need w => exact (same_result (restores ok) xs).symm

variable {n : Nat}

def step (words : BitVec (alphabet.width n)) (i : Fin n) (input : Bytes) :=
  let next := reader.feed (state (alphabet.inspect words i)) input
  (alphabet.patch words i (status next.1),next.2)

theorem frame (xs : Fin n → Status) (i j : Fin n) (input : Bytes) :
    let next := reader.feed (state (xs i)) input
    let (words,rest) := step (alphabet.encodeLanes xs) i input
    rest = next.2 ∧ alphabet.inspect words j = if j = i then status next.1 else xs j := by
  simp only [step,Numbering.read,Numbering.query,true_and]

theorem continueAt (xs : Fin n → Status) (i : Fin n) (input tail : Bytes) :
    let (words,rest) := step (alphabet.encodeLanes xs) i input
    read words i (rest++tail) = reader.fromState (state (xs i)) (input++tail) := by
  have ok : Supported (state (xs i)) := by
    rcases xs i with _|_|c
    · exact trivial
    · exact trivial
    · exact unpack_ok c
  simp only [step,read,Numbering.read,Numbering.query,↓reduceIte]
  rw [status_ok (feed_ok ok input),Scanner.continuation reader (state (xs i)) input tail]

set_option exponentiation.threshold 6000 in
theorem next : alphabet.width 118 = 49*118+2 ∧ codebook.width 118 = 49*118+2 := by
  decide +kernel

end RCompress.Gzip.Resume.Language.Batch
