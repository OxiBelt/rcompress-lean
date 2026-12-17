import RCompress.Formats.Brotli.Snapshots.Order.ShortCharge

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Point

def leftCost (a : Point) := 5*a.prior+4*a.last
def rightCost (a : Point) := 5*a.prior+a.last

def leftOf (a b : Point) :=
  a.total ≤ b.total ∧ (a.total = b.total → a.prior ≤ b.prior)

def rightOf (a b : Point) :=
  a.prior ≤ b.prior ∧ (a.prior = b.prior → a.total ≤ b.total)

variable {a b : Point}

theorem first (ha : a.last ≤ 4) (hb : b.last ≤ 4) :
    a.leftCost ≤ b.leftCost ↔ a.leftOf b := by
  unfold leftCost leftOf total
  omega

theorem second (ha : a.last ≤ 4) (hb : b.last ≤ 4) :
    a.rightCost ≤ b.rightCost ↔ a.rightOf b := by
  unfold rightCost rightOf total
  omega

theorem tightLeft :
    let a : Point := ⟨4,0⟩
    let b : Point := ⟨1,4⟩
    a.leftOf b ∧ ¬b.leftOf a ∧
    4*a.prior+3*a.last = 4*b.prior+3*b.last := by
  simp [leftOf,total]

theorem tightRight :
    let a : Point := ⟨1,4⟩
    let b : Point := ⟨2,0⟩
    a.rightOf b ∧ ¬b.rightOf a ∧
    4*a.prior+a.last = 4*b.prior+b.last := by
  simp [rightOf,total]

end Point

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
