import RCompress.Formats.Deflate.Learned.LearnedWork

namespace RCompress.Deflate.Learned.Cost
open LZ Wave Wave.Joint

/-- Units are abstract. The weights may differ across workloads. -/
structure Weights where
  probe : Nat
  visit : Nat
  issue : Nat
  compare : Nat

structure Counts where
  probes : Nat
  visits : Nat
  proposals : Nat
  tests : Nat
  deriving Repr, BEq

def charge (k : Weights) (c : Counts) :=
  k.probe*c.probes + k.visit*c.visits + k.issue*c.proposals + k.compare*c.tests

def Reduced (x y : Counts) :=
  x.probes ≤ y.probes ∧ y.visits ≤ x.visits ∧ y.proposals ≤ x.proposals ∧ y.tests ≤ x.tests

def gains (k : Weights) (x y : Counts) :=
  k.visit*(x.visits-y.visits) + k.issue*(x.proposals-y.proposals) + k.compare*(x.tests-y.tests)

def overhead (k : Weights) (x y : Counts) := k.probe*(y.probes-x.probes)

variable {x y : Counts}

theorem balance (k : Weights) (ok : Reduced x y) :
    charge k x + overhead k x y = charge k y + gains k x y := by
  obtain ⟨p,v,u,t⟩ := ok
  have a := Nat.mul_le_mul_left k.probe p
  have b := Nat.mul_le_mul_left k.visit v
  have c := Nat.mul_le_mul_left k.issue u
  have d := Nat.mul_le_mul_left k.compare t
  simp only [charge,overhead,gains,Nat.mul_sub]
  omega

theorem threshold (k : Weights) (ok : Reduced x y) :
    charge k y ≤ charge k x ↔ overhead k x y ≤ gains k x y := by
  have := balance k ok
  omega

theorem limit (k : Weights) (ok : Reduced x y) (live : x.probes < y.probes) :
    charge k y ≤ charge k x ↔ k.probe ≤ gains k x y / (y.probes-x.probes) := by
  rw [threshold k ok,Nat.le_div_iff_mul_le (by omega)]
  rfl

def reference (b : Model) (r : Request) (i : Nat) : Counts :=
  let xs := Model.incoming (b.tariff r) r i
  ⟨0,before b r i (r.work.restricted.edges i),xs.length,(Row.order Unit Unit).cost xs⟩

def guardedRow (b : Model) (r : Request) (i : Nat) : Counts :=
  let xs := Model.incoming (guardTariff b r) r i
  ⟨(admitted r.work.restricted r.work.cap i).length,
   visits b r i (r.work.restricted.edges i),xs.length,(Row.order Unit Unit).cost xs⟩

theorem row (b : Model) {r : Request} {i : Nat} (wide : 0 < r.width)
    (after : r.history.length ≤ i) :
    Reduced (reference b r i) (guardedRow b r i) :=
  ⟨Nat.zero_le _,total b wide after⟩

def plus (a b : Counts) : Counts :=
  ⟨a.probes+b.probes,a.visits+b.visits,a.proposals+b.proposals,a.tests+b.tests⟩

theorem joined {p q : Counts} (a : Reduced x y) (b : Reduced p q) :
    Reduced (plus x p) (plus y q) :=
  ⟨Nat.add_le_add a.1 b.1,Nat.add_le_add a.2.1 b.2.1,Nat.add_le_add a.2.2.1 b.2.2.1,
    Nat.add_le_add a.2.2.2 b.2.2.2⟩

theorem linear (k : Weights) (x y : Counts) :
    charge k (plus x y) = charge k x + charge k y := by
  simp only [charge,plus,Nat.mul_add];omega

end RCompress.Deflate.Learned.Cost
