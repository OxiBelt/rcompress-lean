import RCompress.Algorithms.Waves.ShortcutPlan
import RCompress.Algorithms.Waves.RebaseOracle

namespace RCompress.LZ.Wave.Rebase.Policy

structure Choice where
  history : Nat
  price : Nat
  tasks : List Task
  deriving Repr, DecidableEq

def choose (ts : List Token) (menu : List Mode) (f : Fee) (budget allowed : Nat) :
    Option Choice := do
  let cap ← (query ts menu f budget allowed).1
  let path ← Local.plan menu f (Shortcut.program cap ts)
  return ⟨cap,path.cost,path.tasks⟩

def Choice.ops (z : Choice) (ts : List Token) := Shortcut.program z.history ts

structure Certified (ts : List Token) (menu : List Mode) (f : Fee) (budget allowed : Nat)
    (z : Choice) : Prop where
  spec : Program allowed ts (z.ops ts)
  exact : demand (z.ops ts) = z.history
  cap : z.history ≤ allowed
  schedule : Schedule menu (z.ops ts) z.tasks
  price : bill f z.tasks = z.price
  affordable : z.price ≤ budget
  smallest : ∀ xs, Program allowed ts xs → ∀ us, Schedule menu xs us →
    bill f us ≤ budget → z.history ≤ demand xs
  cheapest : ∀ xs, Program allowed ts xs → demand xs ≤ z.history →
    ∀ us, Schedule menu xs us → z.price ≤ bill f us

variable {ts : List Token} {menu : List Mode} {allowed budget c : Nat} {f : Fee}
    {p : Limits} {h out : Bytes} {q : DP.Path} {z : Choice}

theorem Minimum.realize (best : Minimum ts menu f budget allowed c)
    (valid : Expands p h ts out)
    (path : DP.solve menu f (Shortcut.program c ts) = some q) :
    Certified ts menu f budget allowed ⟨c,q.cost,q.tasks⟩ := by
  obtain ⟨le,⟨xs,ok,tasks,live,price⟩,lowest⟩ := best
  have maxProg := maximal valid ok.required_le
  have ⟨solution,eq⟩ := DP.solved path
  have cheap := Nat.le_trans (solution.2 tasks (ok.keeps live)) price
  have minimal : ∀ ys, Program allowed ts ys → ∀ us, Schedule menu ys us →
      bill f us ≤ budget → c ≤ demand ys := by
    intro ys possible us legal under
    exact lowest _ possible.bounded
      ⟨ys,Bounds.adjust possible (Nat.le_refl _),us,legal,under⟩
  have poss := Bounds.adjust maxProg (Nat.le_trans maxProg.bounded le)
  have exact := Nat.le_antisymm maxProg.bounded (minimal _ poss _ solution.1 cheap)
  refine ⟨poss,exact,le,solution.1,eq.symm,Nat.le_trans (Nat.le_of_eq eq) cheap,minimal,?_⟩
  intro ys hit room us yes
  exact Nat.le_trans (Nat.le_of_eq eq) (solution.2 us ((Bounds.adjust hit room).keeps yes))

theorem choice (valid : Expands p h ts out) (menu : List Mode) (f : Fee) (budget allowed : Nat) :
    match choose ts menu f budget allowed with
    | none => ¬ Within ts menu f budget allowed
    | some plan => Certified ts menu f budget allowed plan := by
  have ok := result valid menu f budget allowed
  cases hit : (query ts menu f budget allowed).1 with
  | none =>
    rw [hit] at ok
    simp only [choose,hit,Option.bind_eq_bind,Option.bind_none]
    exact ok
  | some c =>
    rw [hit] at ok
    change Minimum ts menu f budget allowed c at ok
    simp only [choose,hit,Option.bind_eq_bind,Option.bind_some,Local.exactPlan (Shortcut.accurate c valid)]
    cases path : DP.solve menu f (Shortcut.program c ts) with
    | none =>
      obtain ⟨_,mem,tasks,live,_⟩ := ok.2.1
      exact (DP.impossible.mp path tasks (mem.keeps live)).elim
    | some q => exact ok.realize valid path

end RCompress.LZ.Wave.Rebase.Policy

namespace RCompress.LZ.Wave.Rebase.Policy

variable {ts : List Token} {menu : List Mode} {allowed budget : Nat} {f : Fee}
    {p : Limits} {h out : Bytes} {z : Choice}

def Choice.run (z : Choice) (menu : List Mode) (h : Bytes) (ts : List Token) :=
  perform menu h (z.ops ts) z.tasks

theorem Certified.possible (ok : Certified ts menu f budget allowed z) :
    Within ts menu f budget allowed :=
  ⟨_,ok.spec,_,ok.schedule,Nat.le_trans (Nat.le_of_eq ok.price) ok.affordable⟩

theorem Certified.replay (ok : Certified ts menu f budget allowed z)
    (valid : Expands p h ts out) : z.run menu h ts = some out :=
  ok.schedule.execute (ok.spec.read valid)

theorem valid_choice (valid : Expands p h ts out)
    (hit : choose ts menu f budget allowed = some z) : Certified ts menu f budget allowed z := by
  have h := choice valid menu f budget allowed
  rwa [hit] at h

theorem impossible (valid : Expands p h ts out) :
    choose ts menu f budget allowed = Option.none ↔ ¬Within ts menu f budget allowed := by
  constructor
  · intro h
    have ok := choice valid menu f budget allowed
    rwa [h] at ok
  · intro h
    cases hit : choose ts menu f budget allowed with
    | none => rfl
    | some z => exact (h (valid_choice valid hit).possible).elim

end RCompress.LZ.Wave.Rebase.Policy
