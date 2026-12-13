import RCompress.Experiments.SixQuestions

namespace RCompress.Brotli.Encode.Optimal.Burst.Exhibit
open Cache Columns

/-- Internal nodes ask any binary question about the prices.
    A leaf commits to a fixed eight-code vector. -/
inductive Decision where
  | output (codes : List Nat)
  | ask (q : Rates → Bool) (yes no : Decision)

def Decision.depth : Decision → Nat
  | .output _ => 0
  | .ask _ l r => max l.depth r.depth + 1

def Decision.leaves : Decision → List (List Nat)
  | .output ans => [ans]
  | .ask _ l r => l.leaves ++ r.leaves

def Decision.apply (p : Rates) : Decision → List Nat
  | .output x => x
  | .ask q l r => if q p then l.apply p else r.apply p

theorem Decision.limit (t : Decision) : t.leaves.length ≤ 2^t.depth := by
  induction t with
  | output => exact Nat.le_refl _
  | ask q l r ih jh =>
    have left := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left l.depth r.depth)
    have right := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right l.depth r.depth)
    rw [leaves,List.length_append,depth,Nat.pow_succ];omega

theorem Decision.out (p : Rates) (t : Decision) : t.apply p ∈ t.leaves := by
  induction t with
  | output => simp [apply,leaves]
  | ask _ l r left right => simp only [apply,leaves,List.mem_append];split <;> simp [left,right]

theorem lower (t : Decision) (ok : ∀ x ∈ rows, t.apply (bids x) = results (bids x)) :
    6 ≤ t.depth := capacity (fun x m => by rw [← ok _ m];exact t.out _) t.limit

def questions (p : Rates) :=
  Columns.test (short {} p 1) (short {} p 10) (short {} p 2) (short {} p 3) (sell {} p ⟨17,1⟩)

def label (i : Nat) : Price := some ⟨⟨i,0⟩,0⟩

def report (bits : Columns.Trace) : List Nat :=
  let t := Columns.read (label 1) (label 10) (label 2) (label 3) (label 17) bits
  (List.finRange 8).map fun i => (chosen (select prior t) i).code

set_option maxHeartbeats 2000000 in
theorem answers : ∀ x ∈ rows, report (questions (bids x)) = results (bids x) := by decide +kernel

def branch (f : Rates → Bool) (next : Bool → Decision) :=
  Decision.ask f (next true) (next false)

def six := branch (fun p => (questions p).1) fun a =>
  branch (fun p => (questions p).2.1) fun b =>
  branch (fun p => (questions p).2.2.1.1) fun c =>
  branch (fun p => (questions p).2.2.1.2) fun d =>
  branch (fun p => (questions p).2.2.2.1) fun e =>
  branch (fun p => (questions p).2.2.2.2) fun f =>
  Decision.output (report (a,b,(c,d),(e,f)))

theorem pass (p : Rates) (f : Rates → Bool) (next : Bool → Decision) :
    (branch f next).apply p = (next (f p)).apply p := by
  unfold branch
  rw [Decision.apply]
  cases f p <;> rfl

theorem sharp : six.depth = 6 ∧ ∀ x ∈ rows, six.apply (bids x) = results (bids x) := by
  refine ⟨by decide +kernel,?_⟩
  intro x h
  simp only [six,pass,Decision.apply]
  exact answers x h

end RCompress.Brotli.Encode.Optimal.Burst.Exhibit
