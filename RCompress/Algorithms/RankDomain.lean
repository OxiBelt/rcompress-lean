import RCompress.Algorithms.CRCMatrix

namespace RCompress.CRC.Pivot

def span (p : Plan) := p.back+1+p.forward

/-- Number of transposed entries, including any final short column. -/
def seats (p : Plan) (d : Nat) :=
  let x := p.limit+1-d*(p.forward+1)
  let z := d*span p
  d*(x/z)+min d (x%z)

variable {i r d x w : Nat} {p : Plan}

theorem spanLarge (p : Plan) : 0 < span p := by unfold span;omega

theorem spanOne (p : Plan) : 1 ≤ span p := spanLarge p

/-- Moving from a column stride w to one of exactly d cells drops the
    holes after each full group. Trim the last group to the remaining cells. -/
theorem compact (unit : d ≤ w) (live : r < d) :
    w*i+r < x ↔ d*i+r < d*(x/w)+min d (x%w) := by
  have positive : 0 < w := by omega
  have split := Nat.mod_add_div x w
  have endAt := Nat.mod_lt x positive
  rcases Nat.lt_trichotomy i (x/w) with lt|eq|gt
  · have h1 := Nat.mul_le_mul_left w (Nat.succ_le_of_lt lt)
    have h2 := Nat.mul_le_mul_left d (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at h1 h2
    omega
  · subst i;omega
  · have h1 := Nat.mul_le_mul_left w (Nat.succ_le_of_lt gt)
    have h2 := Nat.mul_le_mul_left d (Nat.succ_le_of_lt gt)
    rw [Nat.mul_succ] at h1 h2
    omega

theorem present (pos : 0 < d) (r i : Nat) :
    i < (p.row d r).count ↔
      r+d*((p.row d r).start+span p*i) ≤ p.limit := by
  let g := p.row d r
  have h : i < g.count ↔ g.start+i*g.width < g.stop := by
    rw [← Nat.not_le,RCompress.Pivot.Grid.count,LZ.rounds_le g.pos]
    omega
  rw [h,Nat.mul_comm i,← Nat.not_le,show g.stop = LZ.rounds d (p.limit+1-r) from rfl,
    floorTest pos]
  change ¬ p.limit+1 ≤ r+d*((p.row d r).start+span p*i) ↔ _
  omega

theorem rank (all : p.first = 0) (live : r < d) (i : Nat) :
    i < (p.row d r).count ↔ d*i+r < seats p d := by
  have pos : 0 < d := by omega
  have unit : d ≤ d*span p := by simpa using Nat.mul_le_mul_left d (spanOne p)
  have s : (p.row d r).start = p.forward+1 := by
    simp [RCompress.Pivot.Grid.start,Plan.row,all,LZ.rounds]
  rw [present pos,s,Nat.mul_add,← Nat.mul_assoc d (span p) i,seats]
  rw [← compact unit live]
  omega

end RCompress.CRC.Pivot
