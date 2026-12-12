import RCompress.Algorithms.HashGreedy
import RCompress.Cost.Longer

namespace RCompress.LZ.Graph
open HashIndex

structure Counts where
  visits : Nat := 0
  guarded : Nat := 0
  standard : Nat := 0
  deriving Repr, BEq, Inhabited

def Counts.plus (x y : Counts) : Counts :=
  ⟨x.visits+y.visits,x.guarded+y.guarded,x.standard+y.standard⟩

def per (g : Graph) (i j : Nat) (w : Token) : Counts :=
  if j < i ∧ i-j ≤ g.limits.window then
    let u := cap g.limits g.input i
    ⟨1,probes g.input i j w.size u,checked g.input i j u⟩
  else ⟨1,0,0⟩

def tally (g : Graph) (i : Nat) (w : Token) : Nat → List Nat → Counts
  | 0, _ | _, [] => {}
  | k+1,j::js =>
    if cap g.limits g.input i ≤ w.size ∨ g.limits.window < i-j then {}
    else (g.per i j w).plus (g.tally i (g.update i j w) k js)

def extra (g : Graph) := max 2 g.limits.minLength

theorem one_cost (g : Graph) (i j : Nat) (w : Token) (positive : 0 < w.size) :
    let c := g.per i j w
    c.visits = 1 ∧ c.guarded ≤ c.standard+1 ∧
      c.standard+1 ≤ (g.improve i j w).size + g.extra := by
  simp only [per,extra]
  split
  next valid =>
    have lim := (probes_cap g.input i j w.size (cap g.limits g.input i)).2
    refine ⟨rfl,lim,?_⟩
    rw [check_count]
    dsimp only
    have := improve_bound g i j w
    let n := compareAt g.input i j (cap g.limits g.input i)
    have eq := compare_eq g.input i j (cap g.limits g.input i)
    by_cases long : minimum g.limits ≤ n
    · have hit : g.test i j = some ⟨i-j,minimum g.limits,n⟩ := by
        rw [test,ite_eq_left valid]
        simp only [matchLength,Nat.sub_sub_self (Nat.le_of_lt valid.1)]
        exact ite_eq_left long
      have large := improve_covers hit w
      change n ≤ (g.improve i j w).size at large
      unfold n at large
      omega
    · unfold n minimum at long
      omega
  next => simp;omega

theorem tally_bound (g : Graph) (i : Nat) (w : Token) (depth : Nat) (js : List Nat)
    (positive : 0 < w.size) :
    let c := g.tally i w depth js
    c.visits ≤ depth ∧ c.guarded ≤ c.standard+c.visits ∧
      c.standard+c.visits ≤ depth*((g.run i w depth js).size + g.extra) := by
  induction depth generalizing js w with
  | zero => simp [tally]
  | succ k ih =>
    cases js with
    | nil => simp [tally]
    | cons j js =>
      simp only [tally]
      split
      · simp
      next more =>
        have space : ¬ cap g.limits g.input i ≤ w.size := by omega
        rw [run,ite_eq_right space,update_eq]
        obtain ⟨v,gain,limit⟩ := one_cost g i j w positive
        obtain ⟨visits,guard,price⟩ := ih (g.improve i j w) js
          (Nat.lt_of_lt_of_le positive (improve_bound ..))
        have grow := (maximal g i (g.improve i j w) k js).1
        simp only [Counts.plus,Nat.succ_mul]
        omega

def accounting (g : Graph) (i : Nat) : List Token → Counts
  | [] => {}
  | t::ts =>
    (tally g i (g.seed i) g.depth (row g.index i)).plus (accounting g (i+t.size) ts)

/-- The selected greedy length pays for every prefix inspected in its
    row. Assign a constant additional charge to a mismatch or to a
    match shorter than the minimum. -/
inductive Picks (g : Graph) : Nat → List Token → Prop where
  | endAt {i} : g.input.size ≤ i → Picks g i []
  | pick {i ts} : i < g.input.size → Picks g (i+(g.pick i).size) ts →
      Picks g i (g.pick i :: ts)

variable {g : Graph} {i : Nat} {ts : List Token}

theorem Picks.valid (path : g.Picks i ts) : g.Route i ts := by
  induction path with
  | endAt endPos => exact endPos
  | pick ok _ ih => exact ⟨pick_ok ok,ih⟩

theorem Picks.cost (path : g.Picks i ts) :
    let c := g.accounting i ts
    ts.length ≤ g.input.size-i ∧ c.visits ≤ g.depth*ts.length ∧
    c.guarded ≤ c.standard+c.visits ∧
    c.standard+c.visits ≤ g.depth*(g.input.size-i+ts.length*g.extra) := by
  induction path with
  | endAt => simp [accounting]
  | @pick i ts ok _ ih =>
    have moved := (pick_ok ok).1.move
    have rowCost := tally_bound g i (g.seed i) g.depth (row g.index i) (Nat.zero_lt_succ 0)
    have split : g.input.size-i+(ts.length+1)*g.extra =
        ((g.pick i).size+g.extra) + (g.input.size-(i+(g.pick i).size)+ts.length*g.extra) := by
      rw [Nat.succ_mul]
      omega
    simp only [accounting,List.length_cons,split,Nat.mul_add g.depth ((g.pick i).size+g.extra),
      Nat.mul_succ,Counts.plus]
    unfold Graph.pick at *
    omega

theorem walk_acc (st : Strategy g) (i : Nat) (acc more : List Token) :
    walk st i (acc ++ more) = more.reverse ++ walk st i acc := by
  conv => lhs;rw [walk]
  conv => rhs;arg 2;rw [walk]
  split
  next live => exact walk_acc st _ (_::acc) more
  next => exact List.reverse_append
termination_by g.input.size-i
decreasing_by have := (st.valid i (by assumption)).1.move;omega

theorem picks_greedy (order : g.Ordered) (i : Nat) :
    g.Picks i (parse (greedy g order) i) := by
  rw [parse,walk]
  split
  next lt =>
    have tail := picks_greedy order (i+(g.pick i).size)
    have acc := walk_acc (greedy g order) (i+(g.pick i).size) [] [g.pick i]
    rw [List.nil_append] at acc
    change g.Picks i (walk _ (i+(g.longestAt i).size) [g.longestAt i])
    rw [longestAt_eq order,acc]
    exact .pick lt tail
  next ge => exact .endAt (Nat.le_of_not_gt ge)
termination_by g.input.size-i
decreasing_by have := (pick_ok (g := g) (i := i) (by assumption)).1.move;omega

end RCompress.LZ.Graph
