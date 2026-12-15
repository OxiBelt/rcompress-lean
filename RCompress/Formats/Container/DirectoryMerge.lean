import RCompress.Formats.Container.DirectoryChoice

namespace RCompress.Container.Placement.Streams

def asc (x y : Nat) := decide (x ≤ y)
def desc (x y : Nat) := decide (y ≤ x)

def Ordered (t : Template) := (t.later.map Entry.ptr).Pairwise (· ≤ ·)

def extra (t : Template) := if t.moves then [t.repeated] else []

def backwards (t : Template) :=
  (extra t).merge (t.later.map Entry.ptr).reverse desc

def jump (k a : Nat) := 128^(k+1) - a

/-- A height-three tree combines one stream per possible
    increment of a nine-group pointer field. -/
def combine (xs : List Nat) (i : Nat) : Nat → List Nat
  | 0 => xs.map (jump i)
  | h+1 => (combine xs (i+2^h) h).merge (combine xs i h) asc

def orderedEvents (t : Template) := combine (backwards t) 0 3

end RCompress.Container.Placement.Streams

namespace RCompress.Container.Placement.Streams

variable {t : Template} {xs : List Nat}

theorem backwards_order (h : Ordered t) : (backwards t).Pairwise (fun a b => b ≤ a) := by
  have left : (extra t).Pairwise (fun a b => desc a b = true) := by
    rw [extra];split <;> simp
  have right : (t.later.map Entry.ptr).reverse.Pairwise (fun a b => desc a b = true) := by
    simpa only [Ordered,List.pairwise_reverse,desc,decide_eq_true_eq] using h
  have ord := List.pairwise_merge (le := desc) (by simp [desc];omega)
    (by simp [desc];omega) _ _ left right
  simpa only [backwards,desc,decide_eq_true_eq] using ord

theorem descending (h : xs.Pairwise (fun a b => b ≤ a)) (i k : Nat) :
    (combine xs i k).Pairwise (fun a b => asc a b = true) := by
  induction k generalizing i with
  | zero =>
    rw [combine,List.pairwise_map]
    refine h.imp ?_
    intro a b le
    simp [asc,jump];omega
  | succ k ih =>
    rw [combine]
    exact List.pairwise_merge (le := asc) (by simp [asc];omega) (by simp [asc];omega)
      _ _ (ih (i+2^k)) (ih i)

theorem ordered (h : Ordered t) : (orderedEvents t).Pairwise (· ≤ ·) := by
  simpa only [orderedEvents,asc,decide_eq_true_eq] using descending (backwards_order h) 0 3

theorem backwards_data (t : Template) : (backwards t).Perm (moving t) :=
  (List.merge_perm_append desc).trans
    (List.Perm.append_left (extra t) (List.reverse_perm _))

end RCompress.Container.Placement.Streams

namespace RCompress.Container.Placement.Streams

/-- Reordering by column preserves multiplicities, including zeros. -/
theorem columns (l r : Nat → List Nat) (xs : List Nat) :
    (xs.flatMap l ++ xs.flatMap r).Perm (xs.flatMap fun a => l a ++ r a) := by
  rw [List.perm_iff_count]
  intro v
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.count_append] at ih ⊢
    omega

def interval (i n a : Nat) :=
  (List.range' i n).reverse.map fun j => jump j a

theorem interval_split (i n a : Nat) :
    interval i (n+n) a = interval (i+n) n a ++ interval i n a := by
  have eq := List.range'_append (s := i) (m := n) (n := n) (step := 1)
  rw [Nat.one_mul] at eq
  rw [interval,← eq,List.reverse_append,List.map_append]
  rfl

theorem interval_eq (n a : Nat) : interval 0 n a = gates a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [interval,List.range'_1_concat,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.map_cons,Nat.zero_add,gates,← ih]
    rfl

theorem distribution (xs : List Nat) (i h : Nat) :
    (combine xs i h).Perm (xs.flatMap (interval i (2^h))) := by
  induction h generalizing i with
  | zero =>
    rw [combine,Nat.pow_zero,show interval i 1 = fun a => [jump i a] by funext; simp [interval]]
    induction xs with
    | nil => exact .refl _
    | cons a xs more =>
      rw [List.map_cons,List.flatMap_cons,List.singleton_append]
      exact List.Perm.cons _ more
  | succ h ih =>
    rw [combine,Nat.pow_succ,Nat.mul_two,show interval i (2^h+2^h) =
      fun a => interval (i+2^h) (2^h) a ++ interval i (2^h) a from
      funext (interval_split i (2^h))]
    exact (List.merge_perm_append asc).trans
      (((ih (i+2^h)).append (ih i)).trans (columns _ _ _))

theorem permutation (t : Template) : (orderedEvents t).Perm (events t) := by
  rw [orderedEvents,events]
  have eq : interval 0 (2^3) = fun a => gates a 8 := funext (interval_eq 8)
  have h := distribution (backwards t) 0 3
  rw [eq] at h
  exact h.trans ((backwards_data t).flatMap_right _)

theorem sorted {t : Template} (ok : Ordered t) :
    orderedEvents t = Activation.arrange (events t) :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) (ordered ok) (Activation.order _)
    ((permutation t).trans (Activation.perm _).symm)

end RCompress.Container.Placement.Streams

namespace RCompress.Container.Placement.Streams

/-- Count head comparisons using the recursion of List.merge. -/
def tests (le : Nat → Nat → Bool) : List Nat → List Nat → Nat
  | [], _ | _, [] => 0
  | x::xs, y::ys =>
    if le x y then 1 + tests le xs (y::ys) else 1 + tests le (x::xs) ys
termination_by xs ys => xs.length+ys.length

theorem test_bound (le : Nat → Nat → Bool) (xs ys : List Nat) :
    tests le xs ys ≤ xs.length+ys.length-1 := by
  induction xs generalizing ys with
  | nil => rw [tests];omega
  | cons x xs ih =>
    induction ys with
    | nil => simp [tests]
    | cons y ys inner =>
      have left := ih (y::ys)
      rw [tests]
      simp only [List.length_cons] at left inner ⊢
      split <;> omega

def work (xs : List Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | h+1 =>
    work xs (i+2^h) h + work xs i h +
      tests asc (combine xs (i+2^h) h) (combine xs i h)

theorem length (xs : List Nat) (i h : Nat) :
    (combine xs i h).length = 2^h * xs.length := by
  induction h generalizing i with
  | zero => simp [combine]
  | succ h ih =>
    rw [combine,List.length_merge,ih,ih,Nat.pow_succ,Nat.mul_two,Nat.add_mul]

theorem linear (xs : List Nat) (i h : Nat) :
    work xs i h ≤ h*(2^h*xs.length) := by
  induction h generalizing i with
  | zero => simp [work]
  | succ h ih =>
    rw [work]
    have both := test_bound asc (combine xs (i+2^h) h) (combine xs i h)
    rw [length,length] at both
    have a := ih (i+2^h)
    have b := ih i
    rw [Nat.pow_succ,Nat.mul_two,Nat.add_mul (2^h),Nat.succ_mul h,Nat.mul_add h]
    omega

def compares (t : Template) :=
  tests desc (extra t) (t.later.map Entry.ptr).reverse + work (backwards t) 0 3

theorem budget (t : Template) : compares t ≤ 25 * (moving t).length := by
  have more := linear (backwards t) 0 3
  rw [(backwards_data t).length_eq] at more
  have extraCost := test_bound desc (extra t) (t.later.map Entry.ptr).reverse
  have same : (moving t).length = (extra t).length+(t.later.map Entry.ptr).reverse.length := by
    rw [moving,List.length_append,List.length_reverse];rfl
  rw [compares]
  omega

end RCompress.Container.Placement.Streams

namespace RCompress.Container.Placement.Streams

def candidate (t : Template) :=
  Activation.sweep Activation.frame (staticPart t) (orderedEvents t)

def choose (t : Template) := atSize t (candidate t)

def write (t : Template) : Option Bytes :=
  (choose t).map fun d => Chunk.put (.directory d)

end RCompress.Container.Placement.Streams

namespace RCompress.Container.Placement.Streams
open Activation

variable {t : Template} {xs : Bytes}

theorem same (ok : Ordered t) : candidate t = Placement.solve t := by
  rw [candidate,sorted ok];rfl

theorem choices (ok : Ordered t) : choose t = Placement.choose t := by
  rw [choose,same ok];rfl

theorem identical (ok : Ordered t) : write t = Placement.write t := by
  rw [write,choices ok];rfl

theorem shortest (ok : Ordered t) (hit : write t = some xs) :
    Spans t xs ∧ xs.length = candidate t ∧ ∀ ys, Spans t ys → xs.length ≤ ys.length := by
  rw [identical ok] at hit
  rw [same ok]
  exact Placement.optimal hit

theorem missing (ok : Ordered t) : write t = none ↔ ∀ xs, ¬Spans t xs := by
  rw [identical ok,impossible]

theorem bound (ok : Ordered t) :
    compares t + probes frame (staticPart t) (orderedEvents t) ≤ 33*(moving t).length := by
  have length : (events t).length = 8*(moving t).length := size_gates _
  rw [sorted ok,probes_sorted frame_mono]
  have := budget t
  omega

end RCompress.Container.Placement.Streams

namespace RCompress.Container.Placement.Streams.Examples
open Activation

/-- Independent balanced mergesort comparison model. Count the
    merge of each pair of sorted halves in its recursion tree. -/
def reference (xs : List Nat) : Nat :=
  if xs.length ≤ 1 then 0 else
    let n := xs.length/2
    let a := xs.take n
    let b := xs.drop n
    reference a + reference b + tests asc (arrange a) (arrange b)
termination_by xs.length
decreasing_by all_goals simp;omega

def shape (n scale : Nat) (echo : Bool) : Template :=
  let rows := (List.range n).map (fun i => Trials.row (5+scale*i))
  ⟨[],rows,if echo then 5+scale*(n/2) else 0,echo⟩

end RCompress.Container.Placement.Streams.Examples
