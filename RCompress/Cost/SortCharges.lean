import RCompress.Pipeline.OrderEngine
import RCompress.Cost.Longer

namespace RCompress.LZ.Graph

def ordinary (g : Graph) (i : Nat) (js : List Nat) :=
  (js.map (fun j => checked g.input i j (cap g.limits g.input i))).sum

def touch (g : Graph) (i j floor : Nat) :=
  probes g.input i j floor (cap g.limits g.input i)

def charge (g : Graph) (i floor : Nat) : List Nat → Nat
  | [] => 0
  | j::js =>
    if cap g.limits g.input i ≤ floor then 0
    else g.touch i j floor + charge g i (max floor (g.extension i j floor)) js

def expense (g : Graph) (f : Nat → Nat) (i floor : Nat) (js : List Nat) :=
  g.charge i floor (Fee.cached (fun j => f (i-j)) js)

structure SortWork where
  bytes : Nat := 0
  sort : Nat := 0
  guards : Nat := 0
  deriving Repr, BEq

/-- Project away out-of-window positions. The cost unit is a pair
    of input bytes compared for equality. -/
def survey (g : Graph) (f : Nat → Nat) (good : Nat → Bool) (i floor : Nat) :
    List Nat → SortWork
  | [] => {}
  | j::js =>
    if cap g.limits g.input i ≤ floor then {}
    else if good (i-j) then
      let tail := g.survey f good i (max floor (g.extension i j floor)) js
      ⟨g.touch i j floor + tail.bytes,tail.sort,tail.guards+1⟩
    else ⟨g.expense f i floor (j::js),js.length+1,1⟩

variable {g : Graph} {f good} {i j : Nat} {js : List Nat}

theorem charge_bound (g : Graph) (i floor : Nat) (js : List Nat) :
    g.charge i floor js ≤ cap g.limits g.input i * js.length ∧
    g.charge i floor js ≤ g.ordinary i js + js.length := by
  induction js generalizing floor with
  | nil => simp [charge]
  | cons j js ih =>
    have prev := ih (max floor (g.extension i j floor))
    have le := probes_cap g.input i j floor (cap g.limits g.input i)
    rw [charge,List.length_cons,Nat.mul_succ]
    simp only [ordinary,List.map_cons,List.sum_cons,touch] at *
    split <;> omega

theorem expense_bound (g : Graph) (f : Nat → Nat) (i floor : Nat) (js : List Nat) :
    g.expense f i floor js ≤ cap g.limits g.input i * js.length ∧
    g.expense f i floor js ≤ g.ordinary i js + js.length := by
  have perm : (Fee.cached (fun j => f (i-j)) js).Perm js := by
    rw [Fee.cached_eq];exact List.mergeSort_perm ..
  have bill := g.charge_bound i floor (Fee.cached (fun j => f (i-j)) js)
  rw [perm.length_eq,ordinary,(perm.map _).sum_nat] at bill
  exact bill

def Fits (g : Graph) (i j : Nat) := j < i ∧ i-j ≤ g.limits.window

theorem expense_cons (cert : SuffixCheap g.limits.window f good)
    (first : ∀ z ∈ js, j > z) (valid : ∀ z ∈ j::js, g.Fits i z)
    (cheap : good (i-j) = true) (floor : Nat) (lt : floor < cap g.limits g.input i) :
    g.expense f i floor (j::js) =
      g.touch i j floor + g.expense f i (max floor (g.extension i j floor)) js := by
  let p := fun k => f (i-k)
  have early : Fee.order p (j::js) = j :: Fee.order p js := by
    refine Fee.splice (v := Fee.order p js) (u := []) rfl (by simp) ?_
    intro z mem
    have inside : z ∈ js := (List.mergeSort_perm ..).mem_iff.mp mem
    have := first _ inside
    have := (valid _ List.mem_cons_self).1
    exact cert _ _ cheap (by omega) (by omega) (valid z (List.mem_cons_of_mem _ inside)).2
  rw [expense,expense,Fee.cached_eq,Fee.cached_eq,early,charge,ite_eq_right (Nat.not_le_of_gt lt)]

theorem survey_eq (cert : SuffixCheap g.limits.window f good)
    (order : js.Pairwise (· > ·)) (valid : ∀ z ∈ js, g.Fits i z) (floor : Nat) :
    let w := g.survey f good i floor js
    w.bytes = g.expense f i floor js ∧ w.sort ≤ js.length ∧ w.guards ≤ js.length := by
  induction js generalizing floor with
  | nil => simp [survey,expense,Fee.cached,Fee.order,charge]
  | cons j js ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    obtain ⟨recEq,small,checks⟩ := ih tail (fun x m => valid x (List.mem_cons_of_mem _ m))
      (max floor (g.extension i j floor))
    rw [survey,List.length_cons]
    split
    next full =>
      have zero : ∀ ys, g.charge i floor ys = 0 := by
        intro ys;cases ys <;> simp [charge,full]
      simp [expense,zero]
    next incomplete =>
      split
      next yes =>
        rw [expense_cons cert head valid yes floor (by omega)]
        dsimp only
        exact ⟨by rw [recEq],by omega,by omega⟩
      next => simp

theorem sort_counts (cert : SuffixCheap g.limits.window f good) (order : g.Ordered) (i : Nat) :
    let js := g.eligible i
    let floor := minimum g.limits-1
    let w := g.survey f good i floor js
    w.bytes = g.expense f i floor js ∧ w.sort ≤ js.length ∧ w.guards ≤ js.length ∧
      js.length ≤ g.depth ∧ w.bytes ≤ g.ordinary i js + js.length ∧
      w.bytes ≤ cap g.limits g.input i * js.length := by
  have ordered : (g.eligible i).Pairwise (· > ·) :=
    List.Pairwise.filter _ ((order i).sublist (List.take_sublist ..))
  have valid : ∀ z ∈ g.eligible i, g.Fits i z := fun _ h => by
    unfold Fits;exact of_decide_eq_true (List.mem_filter.mp h).2
  obtain ⟨eq,a,b⟩ := survey_eq cert ordered valid (minimum g.limits-1)
  have small : (g.eligible i).length ≤ g.depth := Nat.le_trans (List.length_filter_le _ _) (g.visit_limit i)
  obtain ⟨c,d⟩ := g.expense_bound f i (minimum g.limits-1) (g.eligible i)
  exact ⟨eq,a,b,small,eq.symm ▸ d,eq.symm ▸ c⟩


def baseline (g : Graph) (i : Nat) (js : List Nat) :=
  js.foldl (fun (w : SortWork) j =>
    let u := cap g.limits g.input i
    let n := compareAt g.input i j u
    {w with bytes := w.bytes + min u (n+1),
            sort := w.sort + if minimum g.limits ≤ n then 1 else 0}) {}

theorem baseline_ok (g : Graph) (i : Nat) :
    g.baseline i (g.eligible i) =
      ⟨g.ordinary i (g.eligible i),(g.candidates i).length,0⟩ := by
  let step := fun (w : SortWork) j =>
    let u := cap g.limits g.input i
    let n := compareAt g.input i j u
    {w with bytes := w.bytes + min u (n+1),
            sort := w.sort + if minimum g.limits ≤ n then 1 else 0}
  have count (xs : List Nat) (w : SortWork) (ok : ∀ j ∈ xs, j < i ∧ i-j ≤ g.limits.window) :
      xs.foldl step w =
        ⟨w.bytes + g.ordinary i xs,w.sort + (xs.filterMap (g.test i)).length,w.guards⟩ := by
    induction xs generalizing w with
    | nil => simp [ordinary]
    | cons j js ih =>
      obtain ⟨here,later⟩ := List.forall_mem_cons.mp ok
      rw [List.foldl_cons,ih _ later,List.filterMap_cons,Graph.test,ite_eq_left here]
      simp only [step,ordinary,List.map_cons,List.sum_cons,check_count,compare_eq,matchLength,
        Nat.sub_sub_self (Nat.le_of_lt here.1)]
      split <;> simp_all only [List.length_cons,Nat.add_zero,
        Nat.add_assoc,Nat.add_comm 1]
  have eq := count (g.eligible i) {} (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  rw [accepted] at eq
  simp only [Nat.zero_add] at eq
  exact eq

/-- The first failed guard is paid for twice in the two-event model.
    Otherwise some suffix, possibly empty, escapes both charges. -/
theorem trade (g : Graph) (f : Nat → Nat) (good : Nat → Bool) (i floor : Nat) (js : List Nat) :
    let w := g.survey f good i floor js
    (w.sort = 0 ∧ w.guards ≤ js.length) ∨
      (0 < w.sort ∧ w.guards + w.sort = js.length+1) := by
  induction js generalizing floor with
  | nil => simp [survey]
  | cons j js ih =>
    have rest := ih (max floor (g.extension i j floor))
    dsimp only at rest
    rw [survey,List.length_cons]
    split
    · simp
    split
    · dsimp only;omega
    · simp [Nat.add_comm]

theorem threshold (chargePerKey chargePerGuard n : Nat) (w : SortWork) (small : w.sort ≤ n) :
    chargePerKey * w.sort + chargePerGuard * w.guards ≤ chargePerKey * n ↔
    chargePerGuard * w.guards ≤ chargePerKey * (n - w.sort) := by
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left chargePerKey small
  omega

end RCompress.LZ.Graph
