import RCompress.Formats.Deflate.XRunModel

namespace RCompress.Deflate.Describe.Transpose
open Joint

def back (w : Nat) (xs : List Nat) := span w xs.reverse

theorem from_left (w : Nat) (xs : List Nat) :
    ∃ pre, xs = pre ++ List.replicate (back w xs) w ∧ pre.getLast? ≠ some w := by
  obtain ⟨eq,stop⟩ := after w xs.reverse
  refine ⟨(xs.reverse.drop (back w xs)).reverse,?_,?_⟩
  · have same := congrArg List.reverse eq
    simpa only [List.reverse_reverse,List.reverse_append,List.reverse_replicate,back] using same
  · simpa only [List.getLast?_reverse,back] using stop

def fragment (w : Nat) : Nat → List Batch
  | 0 => []
  | n+1 => [⟨w,n⟩]

theorem fragment_charge (p : Prices) (w n : Nat) : work p (fragment w n) = fee p w n := by
  cases n with
  | zero => simp [work,fragment,fee]
  | succ n => simp [work,fragment,Batch.size]

theorem no_zeros {w : Nat} (pos : 0 < w) (n : Nat) : group (fragment w n) 0 = [] := by
  cases n <;> simp [group,fragment,Nat.ne_of_gt pos]

theorem merge (a b : List Batch) : group (a++b) 0 = group a 0 ++ group b 0 :=
  List.filter_append ..

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open Pulse

variable {w : Nat} {xs ys : List Nat}

theorem join_left (stop : xs.getLast? ≠ some w) (a : Nat) :
    batches (xs ++ List.replicate a w) = batches xs ++ fragment w a := by
  cases a with
  | zero => simp [fragment]
  | succ a =>
    rw [List.replicate_succ,Flank.before _ _ _ stop,← List.replicate_succ]
    have own : batches (List.replicate (a+1) w) = fragment w (a+1) := by
      have h := Flank.batch (w := w) (xs := []) a (by simp)
      simpa [batches,fragment] using h
    rw [own]

theorem join_right (stop : ys.head? ≠ some w) (b : Nat) :
    batches (List.replicate b w ++ ys) = fragment w b ++ batches ys := by
  cases b with
  | zero => rfl
  | succ b => exact Flank.batch b stop

theorem both (left : xs.getLast? ≠ some w) (right : ys.head? ≠ some w) (a b : Nat) :
    batches (xs ++ List.replicate a w ++ w :: (List.replicate b w ++ ys)) =
    batches xs ++ fragment w (a+1+b) ++ batches ys := by
  have h : List.replicate a w ++ w :: (List.replicate b w ++ ys) =
      List.replicate (a+1+b) w ++ ys := by
    rw [← List.cons_append,← List.replicate_succ,← List.append_assoc,
      List.replicate_append_replicate,show a+(b+1) = a+1+b by omega]
  rw [List.append_assoc,h,show a+1+b = a+b+1 by omega,List.replicate_succ,
    List.cons_append,Flank.before _ _ _ left,← List.cons_append,
    ← List.replicate_succ,join_right right,List.append_assoc]

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open Joint

def bump (p : Prices) (w a b : Nat) : Int :=
  (fee p w (a+1+b) : Int) - fee p w a - fee p w b

theorem insert (xs ys : List Nat) (p : Prices) (w : Nat) :
    (energy p (xs ++ w::ys) : Int) = (energy p xs : Int) + energy p ys +
      bump p w (back w xs) (span w ys) := by
  obtain ⟨pre,old,stop⟩ := from_left w xs
  obtain ⟨tail,right⟩ := after w ys
  generalize back w xs = a at *
  generalize span w ys = b at *
  rw [old,tail,energy,energy,energy,both stop right,join_left stop,join_right right]
  simp only [work_append,fragment_charge,bump,Int.natCast_add]
  omega

theorem zeroes (xs ys : List Nat) {w : Nat} (pos : 0 < w) :
    group (batches (xs++w::ys)) 0 = group (batches xs) 0 ++ group (batches ys) 0 := by
  obtain ⟨pre,old,stop⟩ := from_left w xs
  obtain ⟨tail,right⟩ := after w ys
  generalize back w xs = a at *
  generalize span w ys = b at *
  rw [old,tail,both stop right,join_left stop,join_right right]
  simp only [merge,no_zeros pos,List.append_nil,List.nil_append]

def change (p : Prices) (u v lu ru lv rv : Nat) := bump p v lv rv - bump p u lu ru

theorem difference (p : Prices) (xs ys : List Nat) (u v : Nat) :
    (energy p (xs++v::ys) : Int) - energy p (xs++u::ys) =
      change p u v (back u xs) (span u ys) (back v xs) (span v ys) := by
  rw [insert,insert,change];omega

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open Pulse.Flank

def toRight (a : Array Site) (i w : Nat) :=
  match a[i]? with
  | none => 0
  | some s => if s.width = w then s.more+1-s.offset else 0

def toLeft (a : Array Site) : Nat → Nat → Nat
  | 0,_ => 0
  | i+1,w =>
    match a[i]? with
    | none => 0
    | some s => if s.width = w then s.offset+1 else 0

theorem boundaries {s : Site} {xs l r : List Nat} {i : Nat}
    (ok : Slice xs 0 i s l r) :
    xs.take (i+1) = l ++ List.replicate (s.offset+1) s.width ∧
    xs.drop i = List.replicate (s.more+1-s.offset) s.width ++ r := by
  obtain ⟨form,_,pos,le,_,_⟩ := ok
  rw [form,List.append_assoc,pos]
  constructor
  · rw [List.take_append,List.take_of_length_le (by omega),
      show l.length+s.offset+1-l.length = s.offset+1 by omega,
      List.take_append_of_le_length (by rw [List.length_replicate];omega),
      List.take_replicate,Nat.min_eq_left (by omega)]
  · rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,
      Nat.add_sub_cancel_left,List.drop_append_of_le_length (by simp;omega),List.drop_replicate]

theorem next {u : Nat} {xs : List Nat} (stop : xs.head? ≠ some u)
    (n : Nat) (le : 0 < n) (w : Nat) :
    span w (List.replicate n u ++ xs) = if u = w then n else 0 := by
  split
  next eq => subst w;rw [span_replicate,span_stop stop,Nat.add_zero]
  next ne =>
    rw [show n = n-1+1 by omega,List.replicate_succ,List.cons_append,span,ite_eq_right (Ne.symm ne)]

theorem right (xs : List Nat) (i w : Nat) :
    toRight (table xs) i w = span w (xs.drop i) := by
  by_cases lt : i < xs.length
  · obtain ⟨s,hit,ok⟩ := complete lt
    rw [toRight,hit,(boundaries ok).2,next ok.right _ (by have := ok.inside;omega)]
  · have le := Nat.le_of_not_gt lt
    rw [toRight,Array.getElem?_eq_none (by rw [space];exact le),List.drop_eq_nil_of_le le]
    rfl

theorem left (xs : List Nat) (i w : Nat) (le : i ≤ xs.length) :
    toLeft (table xs) i w = back w (xs.take i) := by
  cases i with
  | zero => rfl
  | succ i =>
    obtain ⟨s,hit,ok⟩ := complete (show i < xs.length by omega)
    have stop : ((xs.take s.start).reverse.head?) ≠ some s.width := by
      rw [List.head?_reverse];exact ok.left
    rw [toLeft,hit,back,(boundaries ok).1,List.reverse_append,List.reverse_replicate,
      next stop _ (by omega)]

end RCompress.Deflate.Describe.Transpose

namespace RCompress.Deflate.Describe.Transpose
open Pulse.Flank

variable {xs : List Nat} {i u : Nat}

theorem factor (hit : xs[i]? = some u) (v : Nat) :
    xs.take i ++ u :: xs.drop (i+1) = xs ∧
    xs.take i ++ v :: xs.drop (i+1) = xs.set i v := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons x xs ih =>
    cases i with
    | zero => simp at hit;subst x;exact ⟨rfl,rfl⟩
    | succ i =>
      obtain ⟨a,b⟩ := ih (by simpa using hit)
      exact ⟨congrArg (x::·) a,congrArg (x::·) b⟩

def single (p : Prices) (a : Array Site) (i u v : Nat) :=
  change p u v (toLeft a i u) (toRight a (i+1) u) (toLeft a i v) (toRight a (i+1) v)

theorem single_eq (hit : xs[i]? = some u) (v : Nat) (p : Prices) :
    single p (table xs) i u v = (energy p (xs.set i v) : Int) - energy p xs := by
  obtain ⟨l,r⟩ := factor hit v
  have le := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hit).choose
  have h := difference p (xs.take i) (xs.drop (i+1)) u v
  rw [l,r] at h
  rw [single,left _ _ _ le,right,left _ _ _ le,right,h]

theorem unchanged {v : Nat} (hit : xs[i]? = some u) (old : 0 < u) (new : 0 < v) :
    Joint.group (batches (xs.set i v)) 0 = Joint.group (batches xs) 0 := by
  obtain ⟨a,b⟩ := factor hit v
  exact ((congrArg (fun ys => Joint.group (batches ys) 0) b).symm.trans
    (zeroes _ _ new)).trans ((zeroes _ _ old).symm.trans
      (congrArg (fun ys => Joint.group (batches ys) 0) a))

end RCompress.Deflate.Describe.Transpose
