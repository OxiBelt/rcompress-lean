import RCompress.Pipeline.SharedRouting

namespace RCompress.Shared.Routing
open Brotli

def linear (n : Nat) : List Dictionary → Nat → Probe
  | [], _ => ⟨none,0⟩
  | d :: ds, id =>
    if id < d.capacity n then ⟨d.get n id,1⟩
    else (linear n ds (id-d.capacity n)).tick

theorem linear_value (n : Nat) (ds : List Dictionary) (id : Nat) :
    (linear n ds id).value = lookup n ds id := by
  induction ds generalizing id with
  | nil => rfl
  | cons d ds ih =>
    rw [linear,lookup]
    split
    · rfl
    · exact ih _

theorem linear_reads (n : Nat) (ds : List Dictionary) (id : Nat) :
    (linear n ds id).reads ≤ ds.length := by
  induction ds generalizing id with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    rw [linear,List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (ih _)

/-- In this restricted machine each internal comparison exposes
    exactly two continuations and each leaf can name only one dictionary.
    Equality with a pivot is not a third independent outcome. -/
inductive Decision where
  | answer (dict : Nat)
  | test (threshold : Nat) (left right : Decision)

def Decision.height : Decision → Nat
  | .answer _ => 0
  | .test _ a b => max a.height b.height + 1

def Decision.outputs : Decision → List Nat
  | .answer i => [i]
  | .test _ a b => a.outputs ++ b.outputs

theorem Decision.capacity (t : Decision) : t.outputs.length ≤ 2^t.height := by
  induction t with
  | answer => exact Nat.le_refl _
  | test k a b left right =>
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left a.height b.height)
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right a.height b.height)
    rw [outputs,List.length_append,height,Nat.pow_succ]
    omega

theorem Decision.lower {t : Decision} (covers : ∀ i < 64, i ∈ t.outputs) : 6 ≤ t.height := by
  have le : 64 ≤ t.outputs.length := by
    have subset : List.range 64 ⊆ t.outputs := fun _ h => covers _ (List.mem_range.mp h)
    have sz := List.Nodup.length_le_of_subset (l₁ := List.range 64) List.nodup_range subset
    simpa using sz
  have high := t.capacity
  by_cases h : t.height ≤ 5
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  · omega

/-- The read counts are totals over one workload trace. A dictionary
    index is built once, and that trace is processed batches times. -/
structure Model where
  setup : Nat
  read : Nat
  batches : Nat
  deriving Repr

def bill (m : Model) (slots reads : Nat) := slots*m.setup + m.batches*reads*m.read

theorem break_even (m : Model) (slots baseline indexed : Nat) :
    bill m slots indexed < bill m 0 baseline ↔
      slots*m.setup < m.batches*(baseline-indexed)*m.read := by
  simp only [bill,Nat.zero_mul,Nat.zero_add,Nat.mul_sub,Nat.sub_mul]
  omega

/-- Each context can independently keep or skip its preferred-entry
    check, with the same base array in either case. -/
def pick (preferred translated : Nat) := decide (preferred ≤ translated)

def dispatch (route : Bool) (n : Nat) (a : Row) (i id : Nat) :=
  if route then focus n a i id else remap n a i id

theorem dispatch_eq {ds : List Dictionary} {i : Nat} (n id : Nat)
    (size : ds.length ≤ 64) (atIdx : i < ds.length) (route : Bool) :
    (dispatch route n (row n ds) i id).value = lookup n (ds[i] :: ds.eraseIdx i) id := by
  unfold dispatch
  split
  · exact focus_eq _ size atIdx _
  · exact remap_eq _ size atIdx _

def routeCost (route : Bool) (v : Nat × Nat) := if route then v.1 else v.2

def individual (xs : List (Nat × Nat)) := (xs.map fun v => routeCost (pick v.1 v.2) v).sum

theorem best_per_context (xs : List (Nat × Nat)) (policy : List Bool)
    (aligned : policy.length = xs.length) :
    individual xs ≤ (List.zipWith routeCost policy xs).sum := by
  induction xs generalizing policy with
  | nil => simp [individual]
  | cons v vs ih =>
    cases policy with
    | nil => contradiction
    | cons b bs =>
      have rest := ih bs (Nat.succ.inj aligned)
      have one : routeCost (pick v.1 v.2) v ≤ routeCost b v := by
        cases b <;> simp [routeCost,pick] <;> split <;> omega
      exact Nat.add_le_add one rest

def uniformDictionary : Dictionary :=
  ⟨⟨[0,0,0,0,1],#[1,2,3,4,5,6,7,8]⟩,#[⟨[],.identity,[]⟩]⟩

theorem bigger_search_cheaper :
    let t := row 4 (List.replicate 6 uniformDictionary)
    (focus 4 t 5 8).reads = 5 ∧ (remap 4 t 5 8).reads = 4 ∧
    (focus 4 t 5 8).value = some [1,2,3,4] := by decide +kernel

structure Layout where
  label : String
  slots : Nat
  reads : Nat
  deriving Repr, BEq, DecidableEq

namespace Layout

def dominates (m : Model) (a b : Layout) :=
  let x := bill m a.slots a.reads
  let y := bill m b.slots b.reads
  a.slots ≤ b.slots ∧ x ≤ y ∧ (a.slots < b.slots ∨ x < y)

instance (m : Model) (a b : Layout) : Decidable (dominates m a b) :=
  by simp only [dominates];infer_instance

def frontier (m : Model) (plans : List Layout) :=
  plans.filter fun a => plans.all fun b => decide (¬dominates m b a)

theorem frontier_iff (m : Model) (plans : List Layout) (a : Layout) :
    a ∈ frontier m plans ↔ a ∈ plans ∧ ∀ b ∈ plans, ¬dominates m b a := by
  simp [frontier,List.all_eq_true]

end Layout
end RCompress.Shared.Routing
