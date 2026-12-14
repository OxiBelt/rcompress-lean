import RCompress.Formats.Brotli.SourceBudget

namespace RCompress.Brotli.Retention
open Resize

theorem assoc (x y z : Budget) : (x.join y).join z = x.join (y.join z) := by
  simp only [Budget.join,Words.assoc,Nat.max_assoc,Bool.or_assoc]

theorem comm (x y : Budget) : x.join y = y.join x := by
  simp only [Budget.join,Words.comm,Nat.max_comm,Bool.or_comm]

theorem same (x : Budget) : x.join x = x := by
  simp [Budget.join,Words.same]

theorem start (x : Budget) : Budget.join {} x = x := by
  simp [Budget.join,Words.join]

theorem stop (x : Budget) : x.join {} = x := by rw [comm,start]

def collect (a d : Nat) : List Site → Budget
  | [] => {}
  | s::ss => (observe a d s).join (collect a d ss)

def record (a d : Nat) (p : Budget) : List Site → Budget
  | [] => p
  | s::ss => record a d (p.join (observe a d s)) ss

theorem record_eq (a d : Nat) (p : Budget) (ss : List Site) :
    record a d p ss = p.join (collect a d ss) := by
  induction ss generalizing p with
  | nil => rw [record,collect,stop]
  | cons s ss ih => rw [record,collect,ih,assoc]

theorem append (a d : Nat) (xs ys : List Site) :
    collect a d (xs++ys) = (collect a d xs).join (collect a d ys) := by
  induction xs with
  | nil => rw [List.nil_append,collect,start]
  | cons s ss ih => rw [List.cons_append,collect,collect,ih,assoc]

theorem replicated (a d : Nat) (ss : List Site) :
    collect a d (ss++ss) = collect a d ss := by rw [append,same]

def Preserves (a d b k : Nat) (ss : List Site) :=
  k ≤ d ∧ ∀ s ∈ ss, address d a s = address k b s

variable {a d b k : Nat} {ss : List Site}

theorem exact :
    Preserves a d b k ss ↔ k ≤ d ∧ (collect a d ss).Fits a d b k := by
  rw [Preserves]
  refine and_congr_right fun clip => ?_
  induction ss with
  | nil => simp [collect,Budget.Fits,Words.Fits]
  | cons s ss ih =>
    rw [List.forall_mem_cons,collect,joined,hit clip,ih]

theorem minimum_window (a d : Nat) (ss : List Site) :
    (collect a d ss).window = min a (bound ss) := by
  induction ss with
  | nil => simp [collect,bound]
  | cons s ss ih =>
    rw [collect,Budget.join,bound,ih,observe,need]
    dsimp only
    split
    · dsimp only; omega
    split <;> dsimp only <;> omega

theorem original (a d : Nat) (ss : List Site) : (collect a d ss).Fits a d a d :=
  (exact.mp (show Preserves a d a d ss from ⟨Nat.le_refl _,fun _ _ => rfl⟩)).2

theorem lower (a d : Nat) (ss : List Site) :
    Preserves a d (collect a d ss).window d ss ∧
    ∀ b k, Preserves a d b k ss → (collect a d ss).window ≤ b := by
  refine ⟨?_,fun _ _ h => (exact.mp h).2.1⟩
  rw [minimum_window]
  exact ⟨Nat.le_refl _,(Resize.floor d a ss).1⟩

end RCompress.Brotli.Retention
