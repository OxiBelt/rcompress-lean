import RCompress.Core.SeenKeys
import RCompress.Algorithms.SegmentScan

namespace RCompress.RMQ

def Tracked (p : Plan) (a : Bank) (f : Values) (start top : Nat) :=
  ∃ ids, Ledger p a f start top ids

variable {p : Plan} {a : Bank} {f g : Values} {i j top : Nat}

theorem Tracked.fetch (o : Tracked p a f i top) (q : Query p i top j) :
    Tracked p (fetch p a f j).1 f i top ∧ (fetch p a f j).2 = best f j (p.group-1) := by
  obtain ⟨_,h⟩ := o
  exact ⟨⟨_,(h.charged q).1⟩,(fetch_eq h.log.toReady q).2⟩

theorem Tracked.descend (o : Tracked p a f (i+1) top)
    (same : ∀ j, i < j → j ≤ top → f j = g j) : Tracked p a g i top := by
  obtain ⟨_,h⟩ := o
  exact ⟨_,h.descend same⟩

end RCompress.RMQ

namespace RCompress.LZ.Bellman.Demand
open RMQ

def sweep (p : RMQ.Plan) (a : Bank) (f : Values) (base i d lo : Nat) (prev : Node) :
    Nat → Bank × Node
  | 0 => (a,prev)
  | n+1 =>
    let (next,h) := fetch p a f (i+lo)
    sweep p next f base i d (lo+p.group) (testHit base i d prev h) n

def grouped (p : RMQ.Plan) (a : Bank) (f : Values) (base i d lo : Nat) (prev : Node) (n : Nat) :=
  if n < p.group then (a,flat f base i d lo prev n)
  else
    let r := p.front (i+lo) n
    let k := (n-r)/p.group
    let first := flat f base i d lo prev r
    let (next,middle) := sweep p a f base i d (lo+r) first k
    (next,flat f base i d (lo+r+p.group*k) middle ((n-r)%p.group))

variable {p : RMQ.Plan} {a : Bank} {f : Values} {i top : Nat}

theorem sweep_eq (ok : Tracked p a f (i+1) top) (base d lo : Nat) (prev : Node) (n : Nat)
    (positive : 0 < lo)
    (inside : i+lo+p.group*n ≤ top+1) (fits : lo+p.group*n ≤ p.horizon+1)
    (aligned : 0 < n → p.aligned (i+lo)) :
    let result := sweep p a f base i d lo prev n
    Tracked p result.1 f (i+1) top ∧ result.2 = flat f base i d lo prev (p.group*n) := by
  induction n generalizing a lo prev with
  | zero => exact ⟨ok,by simp [sweep,flat]⟩
  | succ n ih =>
    have start := aligned (by omega)
    have w := p.positive
    rw [Nat.mul_succ] at inside fits
    have query : Query p (i+1) top (i+lo) := ⟨start,by omega,by omega,by omega⟩
    obtain ⟨next,entry⟩ := ok.fetch query
    have line : p.aligned (i+(lo+p.group)) := by
      rw [← Nat.add_assoc,RMQ.Plan.aligned,Nat.add_mod_right];exact start
    have pay : flat f base i d lo prev p.group =
        testHit base i d prev (fetch p a f (i+lo)).2 := by
      rw [entry,← flat_eq,Nat.sub_add_cancel w]
    obtain ⟨after,eq⟩ := ih next _ (testHit base i d prev (fetch p a f (i+lo)).2)
      (by omega) (by omega) (by omega) (fun _ => line)
    rw [sweep]
    refine ⟨after,eq.trans ?_⟩
    rw [← pay,← flat_join,Nat.mul_succ,Nat.add_comm]

theorem grouped_eq (ok : Tracked p a f (i+1) top) (base d lo : Nat) (prev : Node) (n : Nat)
    (positive : 0 < lo)
    (inside : i+lo+n ≤ top+1) (fits : lo+n ≤ p.horizon+1) :
    let result := grouped p a f base i d lo prev n
    Tracked p result.1 f (i+1) top ∧ result.2 = flat f base i d lo prev n := by
  rw [grouped]
  split
  · exact ⟨ok,rfl⟩
  have parts := p.parts (i+lo) n
  have aligned (used : 0 < p.groups (i+lo) n) :
      p.aligned (i+(lo+p.front (i+lo) n)) := by rw [← Nat.add_assoc];exact p.ready _ _ used
  obtain ⟨after,eq⟩ := sweep_eq ok base d _ (flat f base i d lo prev (p.front (i+lo) n))
    (p.groups (i+lo) n) (by omega) (by omega) (by omega) aligned
  refine ⟨after,?_⟩
  dsimp only
  unfold RMQ.Plan.groups RMQ.Plan.back at parts
  unfold RMQ.Plan.groups at eq
  rw [eq,← flat_join,← flat_join,← Nat.add_assoc,parts]

end RCompress.LZ.Bellman.Demand
