import RCompress.Cost.PivotCover
import RCompress.Algorithms.CRCWalk

namespace RCompress.CRC.Pivot

structure Plan where
  first : Nat
  limit : Nat
  back : Nat
  forward : Nat
  deriving Inhabited, Repr, BEq

def Plan.row (p : Plan) (d r : Nat) : RCompress.Pivot.Grid :=
  ⟨LZ.rounds d (p.first-r),LZ.rounds d (p.limit+1-r),p.back,p.forward⟩

variable {d r n i q : Nat} {p : Plan}

theorem floorTest (pos : 0 < d) :
    LZ.rounds d (n-r) ≤ q ↔ n ≤ r+d*q := by
  rw [LZ.rounds_le pos,Nat.mul_comm q,Nat.sub_le_iff_le_add']

theorem covers (pos : 0 < d) (p : Plan) (r q : Nat) :
    (p.row d r).lo ≤ q ∧ q < (p.row d r).stop ↔
      p.first ≤ r+d*q ∧ r+d*q ≤ p.limit := by
  simp only [Plan.row,← Nat.not_le,floorTest pos]
  omega

theorem belongs (pos : 0 < d) (lower : p.first ≤ n) (upper : n ≤ p.limit) :
    (p.row d (n%d)).lo ≤ n/d ∧ n/d < (p.row d (n%d)).stop := by
  rw [covers pos,Nat.mod_add_div]
  exact ⟨lower,upper⟩

theorem bounds (pos : 0 < d) (h : i < (p.row d r).count) :
    p.first ≤ r+d*(p.row d r).point i ∧ r+d*(p.row d r).point i ≤ p.limit :=
  (covers pos ..).mp (RCompress.Pivot.Grid.placed h)

theorem budget (pos : 0 < d) (lower : p.first ≤ n) (upper : n ≤ p.limit) :
    gap ((p.row d (n%d)).pivot (n/d)) (n/d) ≤ max p.back p.forward := by
  obtain ⟨a,b⟩ := belongs pos lower upper
  have h := (RCompress.Pivot.Grid.found a b).2
  unfold RCompress.Pivot.Grid.near at h
  change _ ≤ _ + p.back ∧ _ ≤ _ + p.forward at h
  unfold gap;omega

def entries (p : Plan) (d r : Nat) :=
  ((p.row d r).anchors.map fun i => shortFactor d (r+d*i)).toArray

theorem size (p : Plan) (d r : Nat) : (entries p d r).size = (p.row d r).count := by
  simp [entries,RCompress.Pivot.Grid.cheap]

theorem stored (live : r < d) (h : i < (p.row d r).count) :
    (entries p d r)[i]? = some (chain d r ((p.row d r).point i)) := by
  simp only [entries,List.getElem?_toArray,List.getElem?_map,RCompress.Pivot.Grid.anchors,
    List.getElem?_range h,Option.map_some,short_eq _ _ (by omega : 0 < d),fromFactor live]

end RCompress.CRC.Pivot
