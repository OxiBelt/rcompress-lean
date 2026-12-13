import RCompress.Core.MinLayout
import RCompress.Algorithms.IntervalSolver

namespace RCompress.LZ.Bellman
open RMQ

/-- A strict comparison against the incumbent. A cached interval must
    prefer its leftmost minimum to preserve the original parse. -/
def testHit (base i d : Nat) (prev : Node) (h : Hit) :=
  if base+h.value < prev.score then Node.mk (base+h.value) (.copy d (h.index-i)) else prev

theorem test_join (base i d : Nat) (prev : Node) (x y : Hit) :
    testHit base i d prev (join x y) =
      testHit base i d (testHit base i d prev x) y := by
  unfold testHit RMQ.join
  grind

def flat (f : Values) (base i d lo : Nat) (prev : Node) : Nat → Node
  | 0 => prev
  | n+1 =>
    let h := testHit base i d prev (point f (i+lo))
    flat f base i d (lo+1) h n

def sweep (p : RMQ.Plan) (a : Cache) (base i d lo : Nat) (prev : Node) : Nat → Node
  | 0 => prev
  | n+1 =>
    let h := testHit base i d prev (a.get p (i+lo))
    sweep p a base i d (lo+p.group) h n

def grouped (p : RMQ.Plan) (a : Cache) (f : Values) (base i d lo : Nat) (prev : Node) (n : Nat) :=
  if n < p.group then flat f base i d lo prev n
  else
    let r := p.front (i+lo) n
    let k := (n-r)/p.group
    let first := flat f base i d lo prev r
    let middle := sweep p a base i d (lo+r) first k
    flat f base i d (lo+r+p.group*k) middle ((n-r)%p.group)

variable {p : RMQ.Plan} {a : Cache} {f : Values} {i top : Nat}

theorem flat_join (f : Values) (base i d lo : Nat) (prev : Node) (m n : Nat) :
    flat f base i d lo prev (m+n) =
      flat f base i d (lo+m) (flat f base i d lo prev m) n := by
  induction m generalizing lo prev with
  | zero => rw [Nat.zero_add,flat,Nat.add_zero]
  | succ m ih =>
    rw [Nat.succ_add,flat,flat,ih]
    rw [show lo+1+m = lo+(m+1) by omega]

theorem flat_eq (f : Values) (base i d lo : Nat) (prev : Node) (n : Nat) :
    flat f base i d lo prev (n+1) =
      testHit base i d prev (RMQ.best f (i+lo) n) := by
  induction n generalizing lo prev with
  | zero => rfl
  | succ n ih =>
    rw [flat,ih,RMQ.best,test_join,Nat.add_assoc]

theorem sweep_eq (ok : Live p a f (i+1) top) (base d lo : Nat) (prev : Node) (n : Nat)
    (positive : 0 < lo)
    (inside : i+lo+p.group*n ≤ top+1) (fits : lo+p.group*n ≤ p.horizon+1)
    (aligned : 0 < n → p.aligned (i+lo)) :
    sweep p a base i d lo prev n = flat f base i d lo prev (p.group*n) := by
  induction n generalizing lo prev with
  | zero => simp [sweep,flat]
  | succ n ih =>
    have start := aligned (by omega)
    have w := p.positive
    have cap := RMQ.Plan.whole start
    rw [Nat.mul_succ] at inside fits
    have entry := ok.stored (i+lo) (by omega) (by omega) start (by omega)
    have line : p.aligned (i+(lo+p.group)) := by
      rw [← Nat.add_assoc,RMQ.Plan.aligned,Nat.add_mod_right];exact start
    have pay : flat f base i d lo prev p.group =
        testHit base i d prev (a.get p (i+lo)) := by
      rw [entry,← flat_eq,cap,Nat.sub_add_cancel w]
    rw [sweep,ih _ _ (by omega) (by omega) (by omega) (fun _ => line),← pay,← flat_join]
    rw [Nat.mul_succ,Nat.add_comm]

theorem grouped_eq (ok : Live p a f (i+1) top) (base d lo : Nat) (prev : Node) (n : Nat)
    (positive : 0 < lo)
    (inside : i+lo+n ≤ top+1) (fits : lo+n ≤ p.horizon+1) :
    grouped p a f base i d lo prev n = flat f base i d lo prev n := by
  rw [grouped]
  split
  · rfl
  dsimp only
  have parts := p.parts (i+lo) n
  have aligned (used : 0 < p.groups (i+lo) n) :
      p.aligned (i+(lo+p.front (i+lo) n)) := by rw [← Nat.add_assoc];exact p.ready _ _ used
  unfold RMQ.Plan.groups RMQ.Plan.back at parts
  unfold RMQ.Plan.groups at aligned
  rw [sweep_eq ok _ _ _ _ ((n-p.front (i+lo) n)/p.group) (by omega) (by omega) (by omega) aligned,
    ← flat_join,← flat_join,← Nat.add_assoc,parts]

theorem constant_eq (len : Nat → Nat) (dist : Nat) (f : Values) (base i d lo : Nat)
    (prev : Node) (n : Nat) (constant : ∀ k, lo ≤ k → k < lo+n → len k + dist = base) :
    scanCosts len dist f i d lo prev n = flat f base i d lo prev n := by
  induction n generalizing lo prev with
  | zero => rfl
  | succ n ih =>
    rw [scanCosts,flat]
    simp only [constant lo (by omega) (by omega),testHit,point,Nat.add_sub_cancel_left]
    exact ih _ _ (fun k l h => constant _ (by omega) (by omega))

end RCompress.LZ.Bellman
