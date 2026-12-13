import RCompress.Core.MinLayout

namespace RCompress.RMQ
abbrev Bank := Array Hit

def clear (p : Plan) (top : Nat) : Bank :=
  Array.replicate p.slots ⟨top+1,0⟩

def cell (a : Bank) (slot : Nat) : Hit := a[slot]?.getD default

structure Ready (p : Plan) (a : Bank) (f : Values) (start top : Nat) : Prop where
  size : a.size = p.slots
  data : ∀ k, k < p.slots →
    let h := cell a k
    top < h.index ∨
    ∃ r, k = p.key r ∧ p.aligned r ∧ start ≤ r ∧ r+p.group ≤ top+1 ∧
      h = best f r (p.group-1)

def found (p : Plan) (a : Bank) (j : Nat) := (cell a (p.key j)).index < j+p.group

instance (p : Plan) (a : Bank) (j : Nat) : Decidable (found p a j) := by
  unfold found;infer_instance

def fetch (p : Plan) (a : Bank) (f : Values) (j : Nat) : Bank × Hit :=
  let k := p.key j
  let h := cell a k
  if h.index < j+p.group then (a,h) else
    let u := best f j (p.group-1)
    (a.setIfInBounds k u,u)

variable {p : Plan} {a : Bank} {f g : Values} {start top i j : Nat}

theorem initial (p : Plan) (f : Values) (start top : Nat) : Ready p (clear p top) f start top := by
  refine ⟨by simp [clear],?_⟩
  intro k lt
  left
  simp [cell,clear,lt]

theorem separated (ai : p.aligned i) (aj : p.aligned j) (lt : i < j) : i+p.group ≤ j := by
  have q : i/p.group < j/p.group := by
    rw [Nat.div_lt_iff_lt_mul p.positive,Nat.mul_comm,Plan.base aj]
    exact lt
  have h := Nat.mul_le_mul_left p.group q
  rw [Nat.mul_succ,Plan.base ai,Plan.base aj] at h
  exact h

structure Query (p : Plan) (start top j : Nat) : Prop where
  aligned : p.aligned j
  low : start ≤ j
  high : j+p.group ≤ top+1
  near : j ≤ start+p.horizon

theorem reuse (ok : Ready p a f start top) (q : Query p start top j) (hit : found p a j) :
    cell a (p.key j) = best f j (p.group-1) := by
  unfold found at hit
  rcases ok.data _ (p.room j) with empty | ⟨r,key,ar,lo,_,eq⟩
  · have := q.high;omega
  by_cases lt : r < j
  · have bound := q.near
    exact False.elim (Plan.apart ar q.aligned lt (by omega) key.symm)
  by_cases gt : j < r
  · have far := separated q.aligned ar gt
    have first := (valid f r (p.group-1)).1
    rw [eq] at hit;omega
  have : r = j := by omega
  subst r;exact eq

theorem update (ok : Ready p a f start top) (q : Query p start top j) :
    Ready p (a.setIfInBounds (p.key j) (best f j (p.group-1))) f start top := by
  refine ⟨by simp [ok.size],?_⟩
  intro k lt
  by_cases e : p.key j = k
  · right
    refine ⟨j,e.symm,q.aligned,q.low,q.high,?_⟩
    subst k
    simp [cell,ok.size,p.room]
  · simpa [cell,e] using ok.data k lt

theorem fetch_eq (ok : Ready p a f start top) (q : Query p start top j) :
    Ready p (fetch p a f j).1 f start top ∧
    (fetch p a f j).2 = best f j (p.group-1) := by
  rw [fetch];dsimp only
  split
  next yes => exact ⟨ok,reuse ok q yes⟩
  next => exact ⟨update ok q,rfl⟩

theorem step (ok : Ready p a f (i+1) top)
    (same : ∀ j, i < j → j ≤ top → f j = g j) : Ready p a g i top := by
  refine ⟨ok.size,?_⟩
  intro k lt
  rcases ok.data k lt with empty | ⟨r,key,ar,lo,hi,eq⟩
  · exact Or.inl empty
  have w := p.positive
  right
  exact ⟨r,key,ar,by omega,hi,eq.trans
    (congr_best (fun j l h => same j (by omega) (by omega)))⟩

end RCompress.RMQ
