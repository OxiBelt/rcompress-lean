import RCompress.Formats.Brotli.Snapshots.Order.OrdinalSavings
import RCompress.Formats.Brotli.Snapshots.Order.SubsetOrders

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

abbrev Sample := List (List Nat)
def Admitted (n : Nat) (ps : Sample) := ∀ xs ∈ ps, xs ⊆ List.range n
def sumWidth (ps : Sample) (order : List Nat) := (ps.map (width order)).sum

def reward (n : Nat) (ps : Sample) : Reward :=
  fun m => (ps.map (fun xs => utility n (key xs) m)).sum

variable {n : Nat} {ps : Sample} {order : List Nat}

theorem account (perm : order.Perm (List.range n)) (ok : Admitted n ps) :
    objective (reward n ps) order + sumWidth ps order = ps.length * bits n := by
  have eq : (ps.map fun xs => objective (utility n (key xs)) order + width order xs) =
      ps.map (fun _ => bits n) :=
    List.map_congr_left fun _ mem => balance perm (ok _ mem)
  have distributeHere := distribute ps (fun xs => utility n (key xs)) order
  unfold reward sumWidth
  rw [distributeHere,←sum_add,eq,List.map_const',List.sum_replicate_nat]

theorem repriced {price : Reward} (same : price = reward n ps) (ok : Admitted n ps)
    (perm : order.Perm (List.range n)) {other : List Nat} (compare : other.Perm (List.range n)) :
    objective price order ≥ objective price other ↔ sumWidth ps order ≤ sumWidth ps other := by
  rw [same]
  have a := account perm ok
  have b := account compare ok
  omega

def best (n : Nat) (ps : Sample) := solve n (reward n ps)

theorem solved (ok : Admitted n ps) :
    (best n ps).Perm (List.range n) ∧
    ∀ other, other.Perm (List.range n) → sumWidth ps (best n ps) ≤ sumWidth ps other := by
  obtain ⟨perm,eq,optimal⟩ := optimum n (reward n ps)
  refine ⟨perm,?_⟩
  intro other h
  have win := optimal other h
  rw [eq] at win
  exact (repriced rfl ok perm h).mp win

end Pages

end RCompress.Brotli.Snapshots.OrderDP
