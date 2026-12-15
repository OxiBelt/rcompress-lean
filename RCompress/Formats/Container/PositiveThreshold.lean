import RCompress.Formats.Container.ActivationWork

namespace RCompress.Container.Placement.Batch
open Activation

def positive (xs : List Nat) := xs.filter (0 < ·)

def growth (a : Nat) := positive (gates a 8)

def listPrice (b : Nat) (as : List Nat) (x : Nat) :=
  quote frame b (as.flatMap growth) x

def quoteAt (b : Nat) (as : List Nat) := Activation.solve frame b (as.flatMap growth)

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch
open Activation

theorem zero (xs : List Nat) (x : Nat) :
    active xs x = active xs 0 + active (positive xs) x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [active_cons,active_cons,positive,List.filter_cons]
    by_cases h : 0 < a
    · rw [ite_eq_left (decide_eq_true h),active_cons]
      unfold positive at ih
      split <;> split <;> omega
    · rw [ite_eq_right (show ¬ decide (0 < a) = true by simpa using h)]
      unfold positive at ih
      split <;> split <;> omega

theorem lift (f : Charge) (b : Nat) (xs : List Nat) :
    quote f b xs = quote f (b+active xs 0) (positive xs) := by
  funext x
  rw [quote,quote,zero xs x,Nat.add_assoc]

theorem agree {p q : Nat → Nat} {x y : Nat} (a : Least p x) (b : Least q y)
    (eq : p = q) : x = y := by
  subst q
  exact Nat.le_antisymm (a.2 _ (Nat.le_of_eq b.1)) (b.2 _ (Nat.le_of_eq a.1))

theorem lift_solve {f : Charge} (mono : Monotone f) (b : Nat) (xs : List Nat) :
    Activation.solve f b xs =
      Activation.solve f (b+active xs 0) (positive xs) :=
  agree (Activation.optimal mono _ _) (Activation.optimal mono _ _) (lift ..)

theorem positive_flat (xs : List Nat) :
    positive (xs.flatMap (fun a => gates a 8)) = xs.flatMap growth := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,positive,List.filter_append,← ih]
    rfl

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch
open Activation

variable {t : Template}

theorem normalize (ok : (shifted t 0).Valid) :
    Placement.solve t = quoteAt (payload (shifted t 0)) (moving t) := by
  rw [Placement.solve,lift_solve frame_mono,payload_eq ok,charge,quoteAt,events,positive_flat]

theorem constant (ok : (shifted t 0).Valid) (x : Nat) :
    quote frame (staticPart t) (events t) x =
      listPrice (payload (shifted t 0)) (moving t) x := by
  rw [lift frame, listPrice,payload_eq ok,charge,events,positive_flat]

theorem events_bound (xs : List Nat) : (xs.flatMap growth).length ≤ 8*xs.length := by
  rw [← positive_flat,← size_gates xs]
  exact List.length_filter_le ..

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch
open Activation.Clock

/-- The pointer stays fixed until the first cut that precedes it. -/
structure Stamp where
  address : Nat
  time : Nat
  deriving BEq, DecidableEq, Repr

def emit (p : Stamp) : List Mark :=
  (growth p.address).map fun t => ⟨t,p.time⟩

def marks (ps : List Stamp) := ps.flatMap emit

def addresses (ps : List Stamp) (i : Nat) :=
  ps.filterMap (fun p => if p.time ≤ i then some p.address else none)

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch
open Activation Activation.Clock

theorem block (p : Stamp) (i : Nat) :
    eligible i (emit p) = if p.time ≤ i then growth p.address else [] := by
  unfold emit eligible
  induction growth p.address with
  | nil => simp
  | cons t ts ih =>
    by_cases h : p.time ≤ i <;>
      simp only [List.map_cons,List.filterMap_cons,h,↓reduceIte,ih]

theorem expand (ps : List Stamp) (i : Nat) :
    eligible i (marks ps) = (addresses ps i).flatMap growth := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have e : eligible i (marks (p::ps)) = eligible i (emit p) ++ eligible i (marks ps) := by
      rw [eligible,marks,List.flatMap_cons,List.filterMap_append];rfl
    rw [e,block,ih]
    by_cases h : p.time ≤ i <;> simp [addresses,h]

theorem length (ps : List Stamp) : (marks ps).length ≤ 8*ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have le : (emit p).length ≤ 8 := by
      rw [emit,List.length_map]
      exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (gates_length p.address 8))
    change (emit p ++ marks ps).length ≤ _
    rw [List.length_append,List.length_cons]
    omega

theorem same {t : Template} {ps : List Stamp} {i : Nat}
    (ok : (shifted t 0).Valid) (eq : addresses ps i = moving t) :
    reference frame (payload (shifted t 0)) (marks ps) i = Placement.solve t := by
  rw [reference,expand,eq,normalize ok];rfl

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch
open Activation Activation.Clock

theorem grows {i j : Nat} (le : i ≤ j) (xs : List Mark) (x : Nat) :
    active (eligible i xs) x ≤ active (eligible j xs) x := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    by_cases h : a.release ≤ i
    · have ge := Nat.le_trans h le
      rw [eligible_cons,eligible_cons,ite_eq_left h,ite_eq_left ge,active_cons,active_cons]
      omega
    rw [eligible_cons,eligible_cons,ite_eq_right h]
    split
    · rw [active_cons];omega
    · exact ih

theorem monotone {f : Charge} (mono : Monotone f) (b : Nat) (xs : List Mark) :
    Monotone (reference f b xs) := by
  intro i j le
  have eq := (Clock.least mono b xs j).1
  refine (Clock.least mono b xs i).2 _ (Nat.le_trans ?_ (Nat.le_of_eq eq))
  exact mono (Nat.add_le_add_left (grows le xs _) _)

theorem perm {a b : List Mark} (eq : a.Perm b) (base i : Nat) :
    reference frame base a i = reference frame base b i := by
  have yes : (eligible i a).Perm (eligible i b) := eq.filterMap _
  exact agree (Clock.least frame_mono base a i) (Clock.least frame_mono base b i)
    (reorder _ _ yes)

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch.Trials
open Activation

def exampleRows (n step : Nat) : List Entry :=
  (List.range n).map fun i => Placement.Trials.row (5+step*i)

def sources (es : List Entry) : List Stamp :=
  es.zipIdx.map fun (e,i) => ⟨e.ptr,es.length-i⟩

def atIndex (es : List Entry) (i : Nat) : Template :=
  ⟨es.take (es.length-i),es.drop (es.length-i),0,false⟩

def scores (rows : List Entry) :=
  let unshifted := payload (Directory.mk 0 rows)
  let xs := marks (sources rows)
  Clock.Cells.prices frame unshifted (rows.length+1) (Clock.Trials.order xs)

end RCompress.Container.Placement.Batch.Trials
