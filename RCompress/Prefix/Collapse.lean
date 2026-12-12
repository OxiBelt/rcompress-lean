import RCompress.Prefix.Synthesis

/-!
When an indexed probe is no more expensive than a scalar test and
lookahead is available, specializing different subtrees can never
beat every uniform root jump. Collapse each plan to its largest useful
lookahead (or scalar), using no more table slots.
-/
namespace RCompress.PrefixCode

def peak (t : Tree) : Plan → Nat
  | .scalar => 0
  | .jump k => match t with | .node .. => k | _ => 0
  | .fork a b => match t with | .node l r => max (peak l a) (peak r b) | _ => 0

def root (k : Nat) := if k = 0 then Plan.scalar else .jump k

theorem root_slots_mono {a b : Nat} (le : a ≤ b) : (root a).slots ≤ (root b).slots := by
  unfold root
  split
  next => exact Nat.zero_le _
  next nz =>
    rw [ite_eq_right (show b ≠ 0 by omega)]
    exact Nat.pow_le_pow_right (by decide) le

theorem root_slots_max (a b : Nat) :
    (root (max a b)).slots ≤ (root a).slots + (root b).slots := by
  rcases Nat.le_total a b with le | le
  · rw [Nat.max_eq_right le]; omega
  · rw [Nat.max_eq_left le]; omega

theorem peak_slots (p : Plan) (t : Tree) : (root (peak t p)).slots ≤ p.slots := by
  induction p generalizing t with
  | scalar => simp [root,peak,Plan.slots]
  | jump k =>
    cases t <;> simp [root,peak,Plan.slots]
    cases k <;> simp [Plan.slots]
  | fork a b ihl ihr =>
    cases t with
    | node l r =>
      exact Nat.le_trans (root_slots_max ..) (Nat.add_le_add (ihl l) (ihr r))
    | _ => simp [root,peak,Plan.slots]

namespace Model

/-- Weighted work excluding table construction. Terminal nodes do not
    issue a probe. -/
def rootTests (m : Model) (t : Tree) (k : Nat) :=
  if k = 0 then m.scalar t
  else match t with
    | .node .. => m.visits t * m.probe + m.residual t k
    | _ => 0

theorem residual_bounds (m : Model) (t : Tree) (k : Nat) :
    m.residual t (k+1) ≤ m.residual t k ∧
    m.residual t k ≤ m.visits t + m.residual t (k+1) := by
  induction k generalizing t with
  | zero =>
    cases t <;> simp [residual,scalar] <;> omega
  | succ k ih =>
    cases t with
    | node l r =>
      have := ih l
      have := ih r
      simp only [residual,visits]
      omega
    | _ => simp [residual]

theorem residual_mono (m : Model) (t : Tree) {a b : Nat} (le : a ≤ b) :
    m.residual t b ≤ m.residual t a := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    by_cases eq : a = b+1
    · simp [eq]
    · exact Nat.le_trans (m.residual_bounds t b).1 (ih (by omega))

variable {m : Model}

theorem cheap_visits (cheap : m.probe ≤ 1) (t : Tree) : m.visits t * m.probe ≤ m.visits t :=
  Nat.le_trans (Nat.mul_le_mul_left _ cheap) (Nat.le_of_eq (Nat.mul_one _))

theorem root_mono (cheap : m.probe ≤ 1) (t : Tree) {a b : Nat} (le : a ≤ b) :
    m.rootTests t b ≤ m.rootTests t a := by
  by_cases zero : b = 0
  · simp [show a = b by omega]
  by_cases empty : a = 0
  · subst a
    have upper := m.residual_mono t (show 1 ≤ b by omega)
    have probe := cheap_visits cheap t
    cases t <;> simp [rootTests,zero,scalar,residual] at * <;> omega
  · cases t <;> simp [rootTests,zero,empty]
    exact m.residual_mono _ le

theorem child_bound (cheap : m.probe ≤ 1) (t : Tree) (k : Nat) :
    m.visits t * m.probe + m.residual t k ≤ m.visits t + m.rootTests t (k+1) := by
  have := (m.residual_bounds t k).2
  have := cheap_visits cheap t
  cases t with
  | node l r => simp only [rootTests,Nat.succ_ne_zero,↓reduceIte]; omega
  | empty | leaf => cases k <;> simp [rootTests,residual,scalar] <;> omega

theorem root_step (cheap : m.probe ≤ 1) (l r : Tree) (k : Nat) :
    m.rootTests (.node l r) k ≤ m.visits (.node l r) + m.rootTests l k + m.rootTests r k := by
  cases k with
  | zero => simp [rootTests,scalar]
  | succ k =>
    have a := child_bound cheap l k
    have b := child_bound cheap r k
    simp only [rootTests,Nat.succ_ne_zero,↓reduceIte] at *
    rw [visits,Nat.add_mul,residual]
    omega

theorem collapse_bound (cheap : m.probe ≤ 1) (t : Tree) (p : Plan) :
    m.rootTests t (peak t p) + m.setup * (root (peak t p)).slots ≤ m.work t p := by
  induction p generalizing t with
  | scalar => simp [peak,work,rootTests,root,Plan.slots]
  | jump k =>
    cases t with
    | node l r =>
      cases k <;> simp [peak,work,jumpWork,rootTests,root,Plan.slots,residual] <;> omega
    | empty | leaf => simp [peak,work,rootTests,root,Plan.slots,scalar]
  | fork a b ihl ihr =>
    cases t with
    | node l r =>
      let u := peak l a
      let v := peak r b
      have left := ihl l
      have right := ihr r
      have cost := root_step cheap l r (max u v)
      have lcost := root_mono cheap l (Nat.le_max_left u v)
      have rcost := root_mono cheap r (Nat.le_max_right u v)
      have slots := Nat.mul_le_mul_left m.setup (root_slots_max u v)
      rw [Nat.mul_add] at slots
      rw [peak,work]
      dsimp only [u,v] at *
      omega
    | empty | leaf => simp [peak,work,rootTests,root,Plan.slots,scalar]

theorem collapse (cheap : m.probe ≤ 1) (t : Tree) (p : Plan) :
    (root (peak t p)).slots ≤ p.slots ∧ m.work t (root (peak t p)) ≤ m.work t p := by
  refine ⟨peak_slots p t, ?_⟩
  have bound := collapse_bound cheap t p
  cases t with
  | node l r =>
    generalize peak (.node l r) p = k at *
    cases k <;> simp [rootTests,root,Plan.slots,work,jumpWork] at * <;> omega
  | empty | leaf => cases p <;> simp [root,peak,work,scalar]

end Model
/-- A complete code with one hot one-bit symbol and eight cold
    four-bit symbols. The cold half alone benefits from a jump. -/
def skewTree : Tree :=
  Tree.compile (entries .shorterFirst (1 :: List.replicate 8 4))

def skewModel : Model := ⟨fun i => if i = 0 then 100 else 1, 2, 0⟩
def skewPlan : Plan := .fork .scalar (.jump 3)

theorem strict_specialization (k : Nat) :
    skewPlan.slots = 8 ∧ skewModel.work skewTree skewPlan = 124 ∧
    skewModel.work skewTree skewPlan < skewModel.work skewTree (root k) := by
  have cost : skewModel.work skewTree skewPlan = 124 := by decide +kernel
  refine ⟨by decide,cost,?_⟩
  rw [cost, root]
  split
  · decide +kernel
  · rw [Model.work, Model.jumpWork]
    have base : skewModel.visits skewTree * skewModel.probe = 216 := by decide +kernel
    omega

end RCompress.PrefixCode
