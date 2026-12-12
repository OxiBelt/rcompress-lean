import RCompress.Prefix.Lookup

/-!
Exact hard-budget synthesis for scalar traversal, an indexed jump with
scalar continuation, or one scalar test followed by independently chosen
child layouts. Budgets count lookup entries. Work counts weighted tests,
indexed probes and table initialization under sufficient lookahead.
-/
namespace RCompress.PrefixCode

structure Model where
  hits : Nat → Nat
  probe : Nat
  setup : Nat

namespace Model

def visits (m : Model) : Tree → Nat
  | .empty => 0
  | .leaf s => m.hits s
  | .node l r => m.visits l + m.visits r

def scalar (m : Model) : Tree → Nat
  | .node l r => m.visits (.node l r) + m.scalar l + m.scalar r
  | _ => 0

def residual (m : Model) (t : Tree) : Nat → Nat
  | 0 => m.scalar t
  | k+1 =>
    match t with
    | .node l r => m.residual l k + m.residual r k
    | _ => 0

def jumpWork (m : Model) (t : Tree) (k : Nat) :=
  m.visits t * m.probe + m.setup * 2^k + m.residual t k

def work (m : Model) (t : Tree) : Plan → Nat
  | .scalar => m.scalar t
  | .jump k => m.jumpWork t k
  | .fork l r =>
    match t with
    | .node a b => m.visits t + m.work a l + m.work b r
    | _ => 0

end Model

def Plan.slots : Plan → Nat
  | .scalar => 0
  | .jump k => 2^k
  | .fork l r => l.slots + r.slots

structure Choice where
  plan : Plan
  weight : Nat
  deriving Inhabited, Repr

def Choice.Sound (m : Model) (t : Tree) (b : Nat) (c : Choice) :=
  c.plan.slots ≤ b ∧ c.weight = m.work t c.plan

def Optimal (m : Model) (t : Tree) (b : Nat) (c : Choice) :=
  c.Sound m t b ∧ ∀ p : Plan, p.slots ≤ b → c.weight ≤ m.work t p

abbrev Rows := Array Choice

def atBudget (r : Rows) (b : Nat) := r[b]?.getD default

def tabulate (b : Nat) (f : Nat → Choice) :=
  ((List.range (b+1)).map f).toArray

variable {m : Model} {t l r : Tree} {b i j : Nat} {left right : Rows}

theorem tabulated (f : Nat → Choice) (le : i ≤ b) :
    atBudget (tabulate b f) i = f i := by
  rw [atBudget,tabulate,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le le)]
  rfl

def jumps (m : Model) (t : Tree) (b : Nat) :=
  ((List.range (b.log2+1)).filter fun k => decide (2^k ≤ b)).map fun k =>
    Choice.mk (.jump k) (m.jumpWork t k)

theorem jumps_iff {c : Choice} :
    c ∈ jumps m t b ↔ ∃ k, 2^k ≤ b ∧ c = ⟨.jump k,m.jumpWork t k⟩ := by
  constructor
  · intro h
    obtain ⟨k,mem,rfl⟩ := List.mem_map.mp h
    exact ⟨k,of_decide_eq_true (List.mem_filter.mp mem).2,rfl⟩
  · rintro ⟨k,le,rfl⟩
    have nz := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) le)
    have lg := (Nat.le_log2 nz).mpr le
    exact List.mem_map.mpr ⟨k,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),decide_eq_true le⟩,rfl⟩

def splitAt (visits : Nat) (left right : Rows) (b i : Nat) : Choice :=
  let l := atBudget left i
  let r := atBudget right (b-i)
  ⟨.fork l.plan r.plan, visits + l.weight + r.weight⟩

def options (m : Model) (t : Tree) (left right : Rows) (b : Nat) :=
  Choice.mk .scalar (m.scalar t) ::
    (jumps m t b ++ (List.range (b+1)).map (splitAt (m.visits t) left right b))

def pick (m : Model) (t : Tree) (left right : Rows) (b : Nat) : Choice :=
  (options m t left right b).minOn Choice.weight (by simp [options])

def Solved (m : Model) (t : Tree) (b : Nat) (r : Rows) :=
  ∀ i ≤ b, Optimal m t i (atBudget r i)

theorem split_sound (a : Solved m l b left) (d : Solved m r b right)
    (le : j ≤ i) (cap : i ≤ b) :
    (splitAt (m.visits (.node l r)) left right i j).Sound m (.node l r) i := by
  obtain ⟨x,cx⟩ := (a j (by omega)).1
  obtain ⟨y,cy⟩ := (d (i-j) (by omega)).1
  constructor
  · change (atBudget left j).plan.slots + (atBudget right (i-j)).plan.slots ≤ i
    omega
  · rw [splitAt]; simp [Model.work,cx,cy]

theorem opt_sound (a : Solved m l b left) (d : Solved m r b right)
    (cap : i ≤ b) {c : Choice} (mem : c ∈ options m (.node l r) left right i) :
    c.Sound m (.node l r) i := by
  rcases List.mem_cons.mp mem with eq | other
  · subst c
    exact ⟨Nat.zero_le _,rfl⟩
  rcases List.mem_append.mp other with jump | fork
  · obtain ⟨k,fit,rfl⟩ := jumps_iff.mp jump
    exact ⟨fit,rfl⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp fork
    exact split_sound a d (Nat.le_of_lt_succ (List.mem_range.mp hj)) cap

theorem pick_optimal (a : Solved m l b left) (d : Solved m r b right)
    (cap : i ≤ b) : Optimal m (.node l r) i (pick m (.node l r) left right i) := by
  refine ⟨opt_sound a d cap List.minOn_mem,?_⟩
  have min : ∀ c ∈ options m (.node l r) left right i,
      (pick m (.node l r) left right i).weight ≤ c.weight :=
    fun _ h => List.apply_minOn_le_of_mem h
  intro plan fit
  cases plan with
  | scalar => exact min _ (List.mem_cons_self ..)
  | jump k =>
    exact min _ (List.mem_cons_of_mem _ (List.mem_append.mpr
      (.inl (jumps_iff.mpr ⟨k,fit,rfl⟩))))
  | fork p q =>
    rw [Plan.slots] at fit
    have low := (a p.slots (by omega)).2 p (Nat.le_refl _)
    have high := (d (i-p.slots) (by omega)).2 q (by omega)
    have bound := min _ (List.mem_cons_of_mem _ (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨p.slots,List.mem_range.mpr (by omega),rfl⟩))))
    rw [Model.work]
    simp only [splitAt] at bound
    omega

/-- Compute all smaller budgets once per subtree. The choice stores
    the model work so joining two subsolutions never walks their plans. -/
def solve (m : Model) (b : Nat) : Tree → Rows
  | .empty | .leaf _ => tabulate b fun _ => ⟨.scalar,0⟩
  | .node l r =>
    let a := solve m b l
    let d := solve m b r
    tabulate b (pick m (.node l r) a d)

theorem solve_optimal (m : Model) (b : Nat) (t : Tree) : Solved m t b (solve m b t) := by
  induction t with
  | empty | leaf =>
    intro i cap
    rw [solve,tabulated _ cap]
    exact ⟨⟨Nat.zero_le _,rfl⟩,fun _ _ => Nat.zero_le _⟩
  | node l r a d =>
    intro i cap
    rw [solve,tabulated _ cap]
    exact pick_optimal a d cap

def synthesize (m : Model) (b : Nat) (t : Tree) := atBudget (solve m b t) b

theorem synthesized (m : Model) (b : Nat) (t : Tree) :
    Optimal m t b (synthesize m b t) ∧ compile t (synthesize m b t).plan = t.read :=
  ⟨solve_optimal m b t b (Nat.le_refl _), compile_equiv ..⟩

end RCompress.PrefixCode
