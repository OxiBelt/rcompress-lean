import RCompress.Cost.DualCuts

namespace RCompress.Brotli.Run.Dual

structure Region where
  lo : Nat
  hi : Nat
  deriving Repr, Inhabited, BEq

def Region.has (r : Region) (j : Nat) := r.lo ≤ j ∧ j ≤ r.hi
def Region.middle (r : Region) := (r.lo+r.hi)/2
def Region.width (r : Region) := r.hi-r.lo+1
def Region.ok (r : Region) := r.lo ≤ r.hi

def Region.follow (r : Region) (l : Line) (goal : Nat) : Option Region :=
  if 32 < l.slots then
    let j := startAt l goal
    if j ≤ r.hi then some ⟨j,r.hi⟩ else none
  else if l.slots < 32 ∧ goal ≤ l.intercept then
    let j := stopAt l goal
    if r.lo ≤ j then some ⟨r.lo,j⟩ else none
  else none

variable {p goal : Nat} {c : Curve} {r next : Region}

theorem Region.valid_mid (ok : r.ok) : r.has r.middle := by
  unfold Region.middle Region.has
  unfold Region.ok at ok;omega

theorem contains (failed : gain c p < goal)
    (j : Nat) (inside : r.has j) (enough : goal ≤ gain c j) :
    ∃ next, r.follow (tangent p c) goal = some next ∧ next.has j := by
  obtain ⟨lo,hi⟩ := inside
  simp only [Region.follow]
  split
  next up =>
    obtain ⟨_,le⟩ := right_cut failed up
    have start := le j enough
    rw [ite_eq_left (Nat.le_trans start hi)]
    exact ⟨_,rfl,start,hi⟩
  next some =>
    split
    next down =>
      obtain ⟨_,le⟩ := left_cut failed down.1 down.2
      have endAt := le j enough
      rw [ite_eq_left (Nat.le_trans lo endAt)]
      exact ⟨_,rfl,lo,endAt⟩
    next bad =>
      have rare : (tangent p c).slots ≤ 32 := by omega
      by_cases same : (tangent p c).slots = 32
      · have := global j same;omega
      have low := impossible (goal := goal) rare (by omega) j;omega

theorem smaller (failed : gain c p < goal) (hit : r.follow (tangent p c) goal = some next) :
    next.ok ∧ ((p < next.lo ∧ next.hi = r.hi) ∨ (next.lo = r.lo ∧ next.hi < p)) := by
  simp only [Region.follow] at hit
  split at hit
  next up =>
    split at hit
    next fits =>
      cases hit
      exact ⟨fits,.inl ⟨(right_cut failed up).1,rfl⟩⟩
    next => contradiction
  next =>
    split at hit
    next down =>
      split at hit
      next fits =>
        cases hit
        exact ⟨fits,.inr ⟨rfl,(left_cut failed down.1 down.2).1⟩⟩
      next => contradiction
    next => contradiction

theorem halves (failed : gain c r.middle < goal)
    (hit : r.follow (tangent r.middle c) goal = some next) :
    next.ok ∧ 2*next.width ≤ r.width := by
  obtain ⟨valid,cut⟩ := smaller failed hit
  refine ⟨valid,?_⟩
  unfold Region.width
  unfold Region.ok at valid
  unfold Region.middle at cut
  omega

end RCompress.Brotli.Run.Dual
