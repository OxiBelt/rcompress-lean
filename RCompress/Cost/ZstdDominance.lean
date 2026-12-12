import RCompress.Cost.QuotientGap

namespace RCompress.Zstd.Quotient
open RCompress.Zstd.Seq FSE

def llChallenge (i j : Nat) :=
  if i ≤ j then (2,2)
  else if i = 1 then (1,1)
  else if j = 2 then (0,1)
  else (1,2)

def mlChallenge (i j : Nat) :=
  if i ≤ j then (3,3)
  else if i = 1 then (5,5)
  else (5,3)

/-- A length-two witness for every ordered pair. The two columns
    can be tested simultaneously. -/
def challenge (a b : Class) : List Sequence :=
  let l := llChallenge a.ll b.ll
  let m := mlChallenge a.ml b.ml
  [⟨l.1,4,m.1⟩,⟨l.2,4,m.2⟩]

def succeeds (a b : Class) :=
  let qs := challenge a b
  qs.all (fun q => decide (sized q ∧ 0 < q.offset ∧ q.offset < 2^29)) &&
    decide (projected a qs = projected b qs + gap a b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem tight : classes.all (fun a => classes.all (succeeds a)) = true := by decide +kernel

variable {a b : Class}

theorem Class.Valid.mem (ok : a.Valid) : a ∈ classes := by
  have m := class_at ok.lift_ok.1
  rwa [ok.lift_ok.2] at m

theorem enough (va : a.Valid) (vb : b.Valid) :
    let qs := challenge a b
    (∀ q ∈ qs, Defaultable q) ∧ projected a qs = projected b qs + gap a b := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp tight a va.mem) b vb.mem
  simpa only [succeeds,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Defaultable] using ok

structure Label where
  state : Class
  bits : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def Label.le (x y : Label) := x.bits + gap x.state y.state ≤ y.bits

instance (x y : Label) : Decidable (x.le y) := by unfold Label.le;infer_instance

def Label.Total (x : Label) (qs : List Sequence) := x.bits + projected x.state qs

def Label.NoWorse (x y : Label) :=
  ∀ qs, (∀ q ∈ qs, Defaultable q) → x.Total qs ≤ y.Total qs

variable {u v w : Label}

theorem dominates (hu : u.state.Valid) (hv : v.state.Valid) : u.le v ↔ u.NoWorse v := by
  unfold Label.le Label.NoWorse Label.Total
  constructor
  · intro within qs ok
    have := future hu hv qs ok
    omega
  · intro all
    obtain ⟨ok,eq⟩ := enough hu hv
    have := all _ ok
    omega

theorem two (le : u.bits+2 ≤ v.bits) : u.le v :=
  Nat.le_trans (Nat.add_le_add_left (gap_le ..) _) le

theorem one_fails :
    let x : Label := ⟨⟨1,1⟩,0⟩
    let y : Label := ⟨⟨0,0⟩,1⟩
    x.Total (challenge x.state y.state) > y.Total (challenge x.state y.state) := by
  decide +kernel

end RCompress.Zstd.Quotient
