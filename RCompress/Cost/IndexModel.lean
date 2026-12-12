import RCompress.Cost.FusedMeter

namespace RCompress.LZ.IndexModel
open Graph HashIndex

/-- Explicit logical storage reservation. Count one bucket cell, link cell,
    chain node or run-length entry as one slot. Tables may have distinct
    lifetimes. This counts reserved capacity across all of them. -/
def single (s n : Nat) := max 1 s + n + n
def double (s n : Nat) := 2*single s n + n

theorem capacities (g : Graph) (s : Nat) (long : 3 ≤ g.limits.minLength) :
    (build s g.input).size = g.input.size ∧
    (RunEnds.secondary g s long).links.size = g.input.size ∧
    (RunEnds.table g.input).size = g.input.size := by
  let key := RunEnds.key s g.input (RunEnds.table g.input)
  have range (i : Nat) : key i < max 1 s := Nat.mod_lt _ (by omega)
  have t := (initial key (max 1 s)).filled range g.input.size
  rw [Nat.zero_add] at t
  exact ⟨(correct _ _).1,t.2.1,(RunEnds.table_exact _).1⟩

def chain (w : Work) := w.visits + w.compared

def plain (s n : Nat) (w : Work) := max 1 s + 6*n + chain w + w.priced + n
def split (s n : Nat) (w : Work) := 2*max 1 s + 15*n + chain w + w.priced + 2*n
def direct (s n both guards : Nat) (w : Work) :=
  2*max 1 s + 15*n + chain w + w.priced + n + both + guards

theorem split_win {a b : Work} (same : a.priced = b.priced) (s n : Nat) :
    split s n b < plain s n a ↔ max 1 s + 10*n + chain b < chain a := by
  unfold split plain
  omega

theorem direct_win {a b : Work} (same : a.priced = b.priced) (s n both guards : Nat) :
    direct s n both guards b < plain s n a ↔
      max 1 s + 9*n + both + guards + chain b < chain a := by
  unfold direct plain
  omega

structure Plan where
  name : String
  work : Nat
  reserve : Nat
  deriving Repr, DecidableEq

def Dominates (p q : Plan) := p.work ≤ q.work ∧ p.reserve ≤ q.reserve ∧
  (p.work < q.work ∨ p.reserve < q.reserve)

instance (p q : Plan) : Decidable (Dominates p q) := by
  unfold Dominates
  infer_instance

def frontier (plans : List Plan) :=
  plans.filter fun p => plans.all fun q => decide (¬ Dominates q p)

theorem frontier_iff (plans : List Plan) (p : Plan) :
    p ∈ frontier plans ↔ p ∈ plans ∧ ¬ ∃ q ∈ plans, Dominates q p := by
  simp [frontier,List.all_eq_true]

end RCompress.LZ.IndexModel
