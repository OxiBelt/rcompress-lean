import RCompress.Formats.Shared.Search.Share.PricedWriter

namespace RCompress.Shared.Search.Trade
open Brotli Share

/-- Logical construction events, target work and reserved key bits.
    All three charges are additive within one resident dictionary plan. -/
structure Bill where
  setup : Nat
  work : Nat
  bits : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

namespace Bill

def zero : Bill := ⟨0,0,0⟩
def add (p q : Bill) : Bill := ⟨p.setup+q.setup,p.work+q.work,p.bits+q.bits⟩

def Fits (p q : Bill) := p.setup ≤ q.setup ∧ p.work ≤ q.work ∧ p.bits ≤ q.bits
instance (p q : Bill) : Decidable (p.Fits q) := by unfold Fits;infer_instance

@[simp] theorem left (p : Bill) : zero.add p = p := by simp [zero,add]
@[simp] theorem right (p : Bill) : p.add zero = p := by simp [zero,add]
theorem assoc (p q r : Bill) : (p.add q).add r = p.add (q.add r) := by
  simp [add,Nat.add_assoc]

theorem Fits.refl (p : Bill) : p.Fits p := by simp [Fits]

variable {a b c d : Bill}

theorem Fits.trans (h : a.Fits b) (g : b.Fits c) : a.Fits c :=
  ⟨Nat.le_trans h.1 g.1,Nat.le_trans h.2.1 g.2.1,Nat.le_trans h.2.2 g.2.2⟩

theorem Fits.antisymm (h : a.Fits b) (g : b.Fits a) : a = b := by
  cases a;cases b
  simp only [Fits] at h g
  congr <;> omega

theorem Fits.add (h : a.Fits b) (g : c.Fits d) : (a.add c).Fits (b.add d) :=
  ⟨Nat.add_le_add h.1 g.1,Nat.add_le_add h.2.1 g.2.1,Nat.add_le_add h.2.2 g.2.2⟩

theorem free (p : Bill) : zero.Fits p := by simp [Fits,zero]

def Efficient (reachable : Bill → Prop) (c : Bill) :=
  reachable c ∧ ∀ d, reachable d → d.Fits c → c = d

end Bill

structure Point where
  bill : Bill
  route : List (Job × Path) := []
  deriving Repr, DecidableEq

def Point.join (p q : Point) : Point := ⟨p.bill.add q.bill,p.route++q.route⟩

def Separate (a b : Point) := ¬a.bill.Fits b.bill ∧ ¬b.bill.Fits a.bill
def Clean (xs : List Point) := xs.Pairwise Separate

theorem independent {p q : Point} (s : Separate p q) (a : Point) :
    Separate (p.join a) (q.join a) := by
  simp only [Separate,Point.join,Bill.add,Bill.Fits,Nat.add_le_add_iff_right] at *
  exact s

end RCompress.Shared.Search.Trade
