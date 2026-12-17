import RCompress.Algorithms.Checkpoint.SparseDiscovery

namespace RCompress.LZ.Checkpoint
open Credit

/-- The two paths use the same key. Count only the parts that can differ,
    with an explicit added summary charge per input token. -/
def price (probe add : Nat) (ops : Nat × Nat) := probe*ops.1 + add*ops.2

def savedWork (w n r : Nat) (ts : List Token) :=
  let old := effort w ts 0
  let now := charge (Credit.bill ts) ts (live n r ts)
  (old.1-now.1, old.2-now.2)

variable {p : Limits} {h x : Bytes} {ts : List Token}

theorem components (ok : Expands p h ts x) (k : Nat) :
    (charge (Credit.bill ts) ts k).1 ≤ (effort p.window ts 0).1 ∧
    (charge (Credit.bill ts) ts k).2 ≤ (effort p.window ts 0).2 := by
  obtain ⟨a,b,_⟩ := invoice ok k
  have le := workLE p.window ts (Nat.zero_le k)
  rw [b,← mass ok k]
  omega

theorem savings (ok : Expands p h ts x) (n r probe add : Nat) :
    price probe add (effort p.window ts 0) =
    price probe add (charge (Credit.bill ts) ts (live n r ts)) +
      price probe add (savedWork p.window n r ts) := by
  obtain ⟨a,b⟩ := components ok (live n r ts)
  simp only [price,savedWork]
  rw [Nat.mul_sub,Nat.mul_sub]
  have := Nat.mul_le_mul_left probe a
  have := Nat.mul_le_mul_left add b
  omega

theorem breakEven (ok : Expands p h ts x) (n r probe add extra : Nat) :
    extra*ts.length + price probe add (charge (Credit.bill ts) ts (live n r ts)) <
      price probe add (effort p.window ts 0) ↔
      extra*ts.length < price probe add (savedWork p.window n r ts) := by
  rw [savings ok n r]
  omega

theorem cold (ok : Expands p h ts x) (n r probe : Nat) :
    price probe 0 (effort p.window ts 0) ≤
      probe*ts.length + price probe 0 (charge (Credit.bill ts) ts (live n r ts)) := by
  have le := Nat.le_trans (budget ok 0).1 (Nat.min_le_left ..)
  have := Nat.mul_le_mul_left probe le
  simp only [price,Nat.zero_mul,Nat.add_zero]
  omega

end RCompress.LZ.Checkpoint
