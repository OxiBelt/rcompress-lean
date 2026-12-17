import RCompress.Formats.Brotli.Snapshots.Order.FilterDominance

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

def Meter.cells (n : Nat) (m : Meter) := m.calls*2^n
def Meter.transitions (n : Nat) (m : Meter) := m.calls*(n*2^n/2)

theorem noMore {a b : State} (h : Less a b) (n : Nat) :
    a.cost.cells n ≤ b.cost.cells n ∧ a.cost.transitions n ≤ b.cost.transitions n :=
  ⟨Nat.mul_le_mul_right _ h.2.2,Nat.mul_le_mul_right _ h.2.2⟩

theorem sumTransitions (n : Nat) (m : Meter) :
    m.transitions n = m.calls*moves n := by rw [Meter.transitions,OrderDP.exact]

variable (h : Filter) (v : Policy) (n : Nat) (xs : List Nat)

theorem work (us : List Nat) :
    let m := (sweep h v n xs us).cost
    let jobs := relevant xs.length us - m.rejected
    m.cells n ≤ 3*jobs*2^n ∧ m.transitions n ≤ 3*jobs*(n*2^n/2) :=
  ⟨Nat.mul_le_mul_right _ (limit h v n xs us).2.2.2,
    Nat.mul_le_mul_right _ (limit h v n xs us).2.2.2⟩

theorem unrestricted :
    let m := (sweep h v n xs (periods xs.length)).cost
    m.cells n ≤ 3*((xs.length-1)/8)*2^n ∧
      m.transitions n ≤ 3*((xs.length-1)/8)*(n*2^n/2) := by
  have bounds := (limit h v n xs (periods xs.length)).2.2.2
  rw [uniquePeriods] at bounds
  have le := Nat.le_trans bounds (Nat.mul_le_mul_left 3 (Nat.sub_le ..))
  exact ⟨Nat.mul_le_mul_right _ le,Nat.mul_le_mul_right _ le⟩

theorem absolute {n : Nat} {xs : List Nat} (s : Scope n xs) :
    let m := (sweep h v n xs (periods xs.length)).cost
    m.cells n ≤ 805109760 ∧ m.transitions n ≤ 6440878080 := by
  have rows := s.rows
  have count : 3*((xs.length-1)/8) ≤ 12285 := by omega
  have grid : 2^n ≤ 65536 := Nat.pow_le_pow_right (by decide : 0 < 2) s.labels
  have moves : n*2^n/2 ≤ 524288 := by
    have h := Nat.mul_le_mul s.labels grid
    omega
  have r := unrestricted h v n xs
  exact ⟨Nat.le_trans r.1 (Nat.mul_le_mul count grid),
    Nat.le_trans r.2 (Nat.mul_le_mul count moves)⟩

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
