import RCompress.Formats.Container.TradeDuality

namespace RCompress.Container.Placement.Trade.Pool

/-- One eligibility comparison per tested head. Count a failing
    test, but no test when there are no opponents left. -/
def checks (cap : Nat) : List Cost → Nat
  | [] => 0
  | a::as => if a.queue ≤ cap then 1 + checks cap as else 1

def pulled (s : Pool) (x : Cost) := s.rest.length - (s.expose x).rest.length

theorem bill (q : Best) (w : Nat) (xs : List Cost) :
    let n := (openAt q w xs).rest.length
    n ≤ xs.length ∧ checks w xs + n = xs.length + (if n = 0 then 0 else 1) := by
  dsimp only
  induction xs generalizing q with
  | nil => simp [checks,openAt]
  | cons a as ih =>
    rw [openAt,checks,List.length_cons]
    split
    · have h := ih (pick q a);omega
    · simp;omega

theorem account (s : Pool) (x : Cost) :
    let n := (s.expose x).rest.length
    s.pulled x+n = s.rest.length ∧
    checks x.queue s.rest = s.pulled x + (if n = 0 then 0 else 1) := by
  have h := bill s.best x.queue s.rest
  dsimp only [pulled,expose] at *
  omega

end RCompress.Container.Placement.Trade.Pool

namespace RCompress.Container.Placement.Trade.Sweep

structure Work where
  heads : Nat
  pulled : Nat
  keys : Nat
  deriving BEq, Repr, Inhabited

def Work.add (p q : Work) := Work.mk (p.heads+q.heads) (p.pulled+q.pulled) (p.keys+q.keys)

/-- Charge one key slot for each consumed record and four per
    target for two inserts and two tests. Empty minima and short
    circuiting can avoid some of these slots. -/
def measure (f : Key) (s : Pool) : List Site → Work
  | [] => ⟨0,0,0⟩
  | a::as =>
    let x := f a
    let sub := measure f ((s.expose x).insert x) as
    Work.add ⟨Pool.checks x.queue s.rest,s.pulled x,s.pulled x+4⟩ sub

theorem no_heads (f : Key) (q : Best) (xs : List Site) :
    (measure f ⟨q,[]⟩ xs).heads = 0 := by
  induction xs generalizing q with
  | nil => rfl
  | cons a as ih => simp [measure,Work.add,Pool.expose,Pool.openAt,Pool.checks,Pool.insert,ih]

theorem linear (f : Key) (s : Pool) (xs : List Site) :
    let w := measure f s xs
    w.heads ≤ s.rest.length+xs.length-1 ∧
    w.pulled ≤ s.rest.length ∧ w.keys = w.pulled+4*xs.length := by
  induction xs generalizing s with
  | nil => simp [measure]
  | cons a as ih =>
    have pair := s.account (f a)
    have recWork := ih ((s.expose (f a)).insert (f a))
    dsimp only [measure,Work.add,List.length_cons,Pool.insert] at recWork ⊢
    dsimp only at pair
    by_cases drained : (s.expose (f a)).rest.length = 0
    · rw [ite_eq_left drained] at pair
      have no := no_heads f (pick (s.expose (f a)).best (f a)) as
      rw [List.eq_nil_of_length_eq_zero drained] at recWork ⊢
      rw [List.length_nil] at recWork
      omega
    · rw [ite_eq_right drained] at pair
      omega

end RCompress.Container.Placement.Trade.Sweep

namespace RCompress.Container.Placement.Trade.Sweep

def traffic (a b : List Site) : Work :=
  Work.add (measure rotated ⟨none,b.map rotated⟩ a)
    (measure Site.cost ⟨none,a.map Site.cost⟩ b)

theorem bound (a b : List Site) :
    let n := a.length+b.length
    let w := traffic a b
    w.heads ≤ 2*(n-1) ∧ w.pulled ≤ n ∧ w.keys ≤ 5*n := by
  have l := linear rotated ⟨none,b.map rotated⟩ a
  have r := linear Site.cost ⟨none,a.map Site.cost⟩ b
  simp only [traffic,Work.add,List.length_map] at l r ⊢
  omega

/-- The target queues can tie at their final values. Repeating
    the final test on a blocked head then attains the head bound. -/
def witness (q : Nat) : Site := ⟨0,0,0,0,0,⟨0,q,0⟩⟩

theorem tight :
    (traffic [witness 0,witness 1] [witness 0,witness 0,witness 1]) = ⟨8,5,25⟩ := by
  rfl

end RCompress.Container.Placement.Trade.Sweep

namespace RCompress.Container.Placement.Trade.Sweep

def costs (m : Nat) : List Cost :=
  List.replicate m (witness 0).cost ++ [(witness 1).cost]

def wing (n : Nat) : List Site := List.replicate n (witness 0) ++ [witness 1]

theorem at_zero (m : Nat) (q : Best) :
    Pool.checks 0 (costs m) = m+1 ∧
      (Pool.openAt q 0 (costs m)).rest = costs 0 := by
  induction m generalizing q with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [show costs (m+1) = (witness 0).cost :: costs m by simp [costs,List.replicate_succ],
      Pool.checks,Pool.openAt]
    obtain ⟨h,e⟩ := ih (pick q (witness 0).cost)
    rw [ite_eq_left (by decide),ite_eq_left (by decide),e,h]
    exact ⟨by omega,rfl⟩

theorem at_one (m : Nat) (q : Best) :
    Pool.checks 1 (costs m) = m+1 ∧
      (Pool.openAt q 1 (costs m)).rest = [] := by
  induction m generalizing q with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [show costs (m+1) = (witness 0).cost :: costs m by simp [costs,List.replicate_succ],
      Pool.checks,Pool.openAt]
    obtain ⟨h,e⟩ := ih (pick q (witness 0).cost)
    rw [ite_eq_left (by decide),ite_eq_left (by decide),e,h]
    exact ⟨by omega,rfl⟩

theorem heavy (f : Key) (n m : Nat) (q : Best) (same : ∀ i, f (witness i) = (witness i).cost) :
    let w := measure f ⟨q,costs m⟩ (wing n)
    w.heads = m+n+1 ∧ w.pulled = m+1 := by
  induction n generalizing q m with
  | zero =>
    rw [show wing 0 = [witness 1] from rfl,measure]
    have h := at_one m q
    simp only [measure,Work.add,same,Pool.pulled,Pool.expose,
      show (witness 1).cost.queue = 1 from rfl,h.1,h.2,List.length_nil]
    simp [costs]
  | succ n ih =>
    rw [show wing (n+1) = witness 0 :: wing n by simp [wing,List.replicate_succ],measure]
    have h := at_zero m q
    simp only [Work.add,same,Pool.pulled,Pool.expose,Pool.insert,
      show (witness 0).cost.queue = 0 from rfl,h.1,h.2]
    have e := ih 0 (pick (Pool.openAt q 0 (costs m)).best (witness 0).cost)
    have len (i : Nat) : (costs i).length = i+1 := by simp [costs]
    rw [len,len]
    dsimp only at e
    omega

end RCompress.Container.Placement.Trade.Sweep

namespace RCompress.Container.Placement.Trade.Sweep

theorem witness_map (f : Key) (n : Nat) (same : ∀ i, f (witness i) = (witness i).cost) :
    (wing n).map f = costs n := by
  simp [wing,costs,same]

theorem sharp (m n : Nat) :
    let w := traffic (wing m) (wing n)
    w.heads = 2*(m+n+1) ∧ w.pulled = m+n+2 ∧ w.keys = 5*(m+n+2) := by
  have r (i : Nat) : rotated (witness i) = (witness i).cost := rfl
  have s (i : Nat) : Site.cost (witness i) = (witness i).cost := rfl
  have a := heavy rotated m n none r
  have b := heavy Site.cost n m none s
  have p := (linear rotated ⟨none,costs n⟩ (wing m)).2.2
  have q := (linear Site.cost ⟨none,costs m⟩ (wing n)).2.2
  have len (i : Nat) : (wing i).length = i+1 := by simp [wing]
  simp only [traffic,Work.add,witness_map rotated _ r,witness_map Site.cost _ s,len] at *
  omega

end RCompress.Container.Placement.Trade.Sweep

namespace RCompress.Container.Placement.Trade.Sweep

theorem rising_witness (n : Nat) (f : Key) (same : ∀ i, f (witness i) = (witness i).cost) :
    Rising f (wing n) := by
  rw [Rising,wing,List.pairwise_append]
  simp [same,Before]
  simp [witness]

theorem admissible (m n : Nat) : Separated (wing m) (wing n) := by
  constructor
  · exact rising_witness _ _ (fun _ => rfl)
  · exact rising_witness _ _ (fun _ => rfl)
  · intro a ha b hb
    simp only [wing,List.mem_append,List.mem_replicate,List.mem_singleton] at ha hb
    rcases ha with ⟨_,rfl⟩|rfl <;> rcases hb with ⟨_,rfl⟩|rfl <;> exact Nat.le_refl _

end RCompress.Container.Placement.Trade.Sweep
