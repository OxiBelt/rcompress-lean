import RCompress.Algorithms.Reservation.BatchAggregate

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

theorem peakPair {x y z : Bill} (xy : Crosses x y) (yz : Crosses y z) :
    transient x z ≤ max (transient x y) (transient y z) := by
  have low := xy.priced.1
  have hi := yz.priced.1
  unfold transient
  split <;> split <;> split <;> omega

variable {a : History} {w : Nat} {h : Bytes} {plan : List Nat}

theorem fuse (ok : Holds a w plan h) (xs : Chunks) :
    let start := a.control.bill
    let finish := (pushAll a xs).control.bill
    let c := cost a xs
    writes start finish ≤ c.slots ∧
      work start finish (flatten xs).length ≤ c.requests ∧
      transient start finish ≤ max start.held c.peak := by
  induction xs generalizing a h with
  | nil => simp [pushAll,cost,flatten,writes,materialize,work,transient]
  | cons x xs ih =>
    have prior := stepBounds ok x
    have follow := through (pushed ok x) xs
    have charge := compose prior follow
    have steps := paired prior follow x.size (flatten xs).length
    have space := peakPair prior follow
    have rest := ih (pushed ok x)
    have onEdge : (push a x).control.bill.held ≤
        transient a.control.bill (push a x).control.bill := by
      have := prior.priced.1
      rw [transient]
      split <;> omega
    simp only [pushAll,List.foldl_cons,cost,flatten,List.flatMap_cons,
      List.length_append,Array.length_toList] at rest steps charge space ⊢
    omega

theorem optimal (ok : Holds a w plan h) (xs : Chunks) :
    let merged := [(flatten xs).toArray]
    Same (pushAll a merged) (pushAll a xs) ∧
    (cost a merged).slots ≤ (cost a xs).slots ∧
    (cost a merged).requests ≤ (cost a xs).requests ∧
    (cost a merged).peak ≤ max a.control.bill.held (cost a xs).peak := by
  intro merged
  have matchResult := cuts (xs := merged) (ys := xs) ok (by simp [merged,flatten])
  have eq : (push a (flatten xs).toArray).control = (pushAll a xs).control := matchResult.1
  refine ⟨matchResult,?_⟩
  simp only [merged,cost,eq,List.size_toArray,Nat.add_zero,Nat.max_zero]
  exact fuse ok xs

end Batch

end Buffer

end RCompress.LZ.Reservation
