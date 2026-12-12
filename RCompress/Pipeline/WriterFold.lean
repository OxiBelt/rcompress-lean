import RCompress.Pipeline.WriterGroups

namespace RCompress.Wire.Writer
open Grouping

variable {α : Type} {s : Writer}

def feed (limit : Nat) (encode : α → Reservoir) (s : Writer) (xs : List α) :=
  xs.foldl (fun a x => push limit a (encode x)) s

def Legal (limit : Nat) (encode : α → Reservoir) (x : α) :=
  (encode x).Valid ∧ (encode x).size + 7 ≤ limit

def Limited (limit : Nat) (s : Writer) := s.Valid ∧ s.pending.size ≤ limit

variable {limit : Nat} {encode : α → Reservoir} {xs : List α}

theorem feed_ok (initial : s.Valid) (all : ∀ x ∈ xs, (encode x).Valid) :
    (feed limit encode s xs).Valid ∧
    (feed limit encode s xs).bits = s.bits ++ xs.flatMap (fun x => (encode x).bits) := by
  induction xs generalizing s with
  | nil => exact ⟨initial,(List.append_nil _).symm⟩
  | cons x xs ih =>
    obtain ⟨fit,rest⟩ := List.forall_mem_cons.mp all
    obtain ⟨ok,eq⟩ := push_ok (w := limit) initial fit
    rw [feed,List.foldl_cons,← feed]
    obtain ⟨valid,bits⟩ := ih ok rest
    exact ⟨valid,by rw [bits,eq,List.flatMap_cons,List.append_assoc]⟩

theorem feed_append (limit : Nat) (encode : α → Reservoir) (s : Writer) (xs ys : List α) :
    feed limit encode s (xs ++ ys) = feed limit encode (feed limit encode s xs) ys :=
  List.foldl_append

theorem fit_all (initial : Limited limit s) (all : ∀ x ∈ xs, Legal limit encode x) :
    Limited limit (feed limit encode s xs) := by
  induction xs generalizing s with
  | nil => exact initial
  | cons x xs ih =>
    obtain ⟨⟨valid,cap⟩,rest⟩ := List.forall_mem_cons.mp all
    exact ih ⟨(push_ok initial.1 valid).1,push_size initial.1 cap⟩ rest

theorem fit_prefix {tail : List α} (initial : Limited limit s)
    (all : ∀ x ∈ xs ++ tail, Legal limit encode x) :
    (feed limit encode s xs).pending.data < 2^limit := by
  have fit := fit_all (xs := xs) initial (encode := encode) (fun x hx =>
    all _ (List.mem_append.mpr (.inl hx)))
  exact Nat.lt_of_lt_of_le fit.1 (Nat.pow_le_pow_right (by decide : 0 < 2) fit.2)

def trace (limit : Nat) (encode : α → Reservoir) (s : Writer) (total : Nat) :
    List α → Writer × Nat
  | [] => (s,total)
  | x::xs =>
    let next := if limit < s.pending.size + (encode x).size then total+1 else total
    trace limit encode (push limit s (encode x)) next xs

theorem trace_writer (limit : Nat) (encode : α → Reservoir) (s : Writer) (count : Nat)
    (xs : List α) : (trace limit encode s count xs).1 = feed limit encode s xs := by
  induction xs generalizing s count with
  | nil => rfl
  | cons x xs ih => rw [trace,ih];rfl

def widths (encode : α → Reservoir) (xs : List α) := xs.map fun x => (encode x).size

theorem plan_eq (ok : s.Valid) (all : ∀ x ∈ xs, (encode x).Valid) (count : Nat) :
    plan limit ⟨s.pending.size,count⟩ (widths encode xs) =
      ⟨(feed limit encode s xs).pending.size,(trace limit encode s count xs).2⟩ := by
  induction xs generalizing s count with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨valid,tail⟩ := List.forall_mem_cons.mp all
    let num := if limit < s.pending.size+(encode x).size then count+1 else count
    have action : next limit ⟨s.pending.size,count⟩ (encode x).size =
        ⟨(push limit s (encode x)).pending.size,num⟩ := by
      unfold next push num
      by_cases fits : s.pending.size+(encode x).size ≤ limit
      · simp [fits,Nat.not_lt_of_ge fits,insert,Reservoir.join,State.keep]
      · simp [fits,Nat.lt_of_not_ge fits,insert,Reservoir.join,State.release,(drained ok).2.2.1,phase]
    rw [widths,List.map_cons,plan,List.foldl_cons,action,← widths,← plan,ih (push_ok ok valid).1 tail]
    rfl

theorem minimum_drains {other : Grouping.State} (ok : s.Valid)
    (all : ∀ x ∈ xs, (encode x).Valid)
    (alternative : Schedule limit ⟨s.pending.size,0⟩ (widths encode xs) other) :
    (trace limit encode s 0 xs).2 +
        (if 8 ≤ (feed limit encode s xs).pending.size then 1 else 0) ≤ other.total := by
  have h := (optimal alternative).2.1
  rw [plan_eq ok all] at h
  exact h

end RCompress.Wire.Writer
