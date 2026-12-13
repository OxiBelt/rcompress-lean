import RCompress.Cost.DynamicFees

namespace RCompress.Deflate.Reprice
open LZ RCompress.Deflate.Dynamic Wire

def lengthTable (ls : Array Nat) (escape : Nat) :=
  ((List.range 259).map (matchFee ls escape)).toArray

def fromLength (a : Array Nat) (n : Nat) := a[n]?.getD 0

def fromDistance (ds : Array Nat) (z d : Nat) :=
  let x := Arithmetic.distance d
  code ds z x.symbol + x.width

def separate (b : Books) (z : Nat) : Bellman.Separate limits (fees b z) where
  lengthCost := fromLength (lengthTable b.literals.toArray z)
  distanceCost := fromDistance b.distances.toArray z
  agrees := by
    intro d n pos ok
    have cap : n ≤ 258 := ok.2.2.2
    rw [fromLength,lengthTable,List.getElem?_toArray,List.getElem?_map,
      List.getElem?_range (by omega),fromDistance,Arithmetic.distance_eq pos ok.1]
    rfl

/-- Capture tables at the solver boundary, outside the literal loop. -/
@[noinline] def tableSolver (g : Graph) (ls ds : Array Nat) (z : Nat)
    (splits : Bellman.Separate g.limits (price ls ds z)) :=
  Bellman.ranked g (price ls ds z) splits

def solve (g : Graph) (same : g.limits = limits) (b : Books) (z : Nat) :=
  tableSolver g b.literals.toArray b.distances.toArray z (same.symm ▸ separate b z)

structure Task (h xs : Bytes) where
  graph : Graph
  profile : graph.limits = limits
  data : graph.input = (h ++ xs).toArray

def indexed (h xs : Bytes) (slots depth : Nat) : Task h xs :=
  ⟨Shortest.graph h xs slots depth,rfl,rfl⟩

variable {h xs : Bytes} {ts : List Token} {b : Books}

def Task.path (t : Task h xs) (b : Books) (z : Nat) :=
  Bellman.parse (solve t.graph t.profile b z) h.length

def Task.route (t : Task h xs) (ts : List Token) := t.graph.Route h.length ts

theorem Task.valid (t : Task h xs) (legal : t.route ts) : Expands limits h ts xs := by
  have semantic := Graph.legal_route legal
  rw [t.profile,t.data] at semantic
  exact (parse_initial ..).mp semantic

theorem Task.reaches (t : Task h xs) (b : Books) (z : Nat) : t.route (t.path b z) :=
  Bellman.parse_valid _ _

theorem Task.min (t : Task h xs) (b : Books) (z : Nat) (ok : t.route ts) :
    paid b z (t.path b z) ≤ paid b z ts := by
  have live : h.length ≤ t.graph.input.size := by simp [t.data]
  exact Bellman.parse_min _ live ok

/-- One feasible path certifies the whole exclusion scheme. -/
theorem Task.supported (t : Task h xs) (ok : t.route ts) (active : Ready b.ll b.dd ts) :
    Ready b.ll b.dd (t.path b (hard xs)) := by
  have limit := below (t.valid ok) active
  exact ready_below (t.valid (t.reaches ..)) active.1 (Nat.lt_of_le_of_lt (t.min _ _ ok) limit)

theorem Task.minimum (t : Task h xs) (ok : t.route ts) (active : Ready b.ll b.dd ts) :
    (body b.ll b.dd (t.path b (hard xs))).length ≤ (body b.ll b.dd ts).length := by
  rw [payload (t.supported ok active) (hard xs),payload active (hard xs)]
  exact Nat.add_le_add_right (t.min _ _ ok) _

theorem Task.retrained (t : Task h xs) (ok : t.route ts) (active : Ready b.ll b.dd ts) :
    let next := t.path b (hard xs)
    let new := Training.train next
    (body new.ll new.dd next).length ≤ (body b.ll b.dd ts).length :=
  Nat.le_trans (Training.minimum (t.valid (t.reaches ..)) b (t.supported ok active))
    (t.minimum ok active)

theorem full (slots depth : Nat) (wide : 32768 ≤ depth) (path : Expands limits h ts xs)
    (active : Ready b.ll b.dd ts) :
    (body b.ll b.dd ((indexed h xs slots depth).path b (hard xs))).length ≤
      (body b.ll b.dd ts).length :=
  Task.minimum _ ((Graph.complete_iff (by decide : 3 ≤ limits.minLength) wide).mpr
    ((parse_initial ..).mpr path)) active

end RCompress.Deflate.Reprice
