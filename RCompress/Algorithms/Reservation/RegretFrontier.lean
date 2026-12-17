import RCompress.Algorithms.Reservation.ProfileSize

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

structure Point where
  parent : Nat
  writes : Nat
  excess : Nat
  deriving DecidableEq, Repr

def describe (s : Shape) (v j : Nat) : Point :=
  ⟨j,v+fee s j,v-gain s j⟩

def points (s : Shape) (v : Nat) :=
  if v = 0 then [Point.mk 0 0 0]
  else (cuts s v).map (fun k => describe s v (pivot s v k))

def observe (p : Budget) (v : Nat) (xs : List Nat) : Point :=
  ⟨top xs.tail,xs.sum,loss p v xs⟩

theorem describeEq {s : Shape} {p : Budget} (ok : Applies p s) (v : Nat) :
    points s v = (frontier s v).map (observe p v) := by
  rw [points,frontier]
  split
  next z =>
    subst v
    rfl
  next =>
    rw [List.map_map]
    apply List.map_congr_left
    intro k live
    have lt := (selected.mp live).1
    have eq := score ok lt
    have high : top (chain s (pivot s v k)) = pivot s v k := (best ok _).1.1.last
    have same : loss p v (candidate s v k) = v-gain s (pivot s v k) := by omega
    rw [Function.comp_apply,observe,same,describe,candidate,List.tail_cons,high,List.sum_cons]
    rfl

theorem described {s : Shape} {p : Budget} (ok : Applies p s) {v : Nat} {q : Point} :
    q ∈ points s v ↔ ∃ xs, Efficient p v xs ∧ observe p v xs = q := by
  rw [describeEq ok,List.mem_map]
  simp only [complete ok]

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
