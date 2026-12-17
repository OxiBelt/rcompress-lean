import RCompress.Formats.Brotli.Segmentation.ReachSets

namespace RCompress.Brotli.Segment

def graph (d : Nat) : Graph Nat := ⟨d^d,table d [],List.range d,prepend d⟩

def Can (d n c : Nat) := ∃ xs, Accepts d xs ∧ xs.length = n ∧ table d xs = c
def Seen (d n c : Nat) := ∃ k ≤ n, Can d k c

def support (bound mask : Nat) := (List.range bound).filter (mask.testBit ·)
def states (d n : Nat) := support (d^d) ((graph d).layer n)
def catalogue (d n : Nat) := support (d^d) ((graph d).through n)

theorem graphCode {d : Nat} {xs : List Nat} (h : Accepts d xs) :
    (graph d).code xs = table d xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨lo,ok⟩ := List.forall_mem_cons.mp h
    change prepend d x ((graph d).code xs) = _
    rw [ih ok,prepend_eq lo ok]

theorem symbols (d : Nat) (xs : List Nat) :
    (∀ x ∈ xs, x ∈ (graph d).symbols) ↔ Accepts d xs := by
  simp [graph,Accepts]

theorem layer (d n c : Nat) : ((graph d).layer n).testBit c ↔ Can d n c := by
  have bound : ∀ xs, (∀ x ∈ xs, x ∈ (graph d).symbols) →
      (graph d).code xs < (graph d).bound := by
    intro xs ok
    have h := (symbols d xs).mp ok
    rw [graphCode h]
    exact validTable h
  rw [Graph.layer_iff _ bound,Can]
  refine exists_congr fun xs => ?_
  rw [symbols]
  exact and_congr_right fun h => by rw [graphCode h]

theorem through (d n c : Nat) : ((graph d).through n).testBit c ↔ Seen d n c := by
  simp only [Graph.through_iff,layer,Seen]

theorem supportExact (bound mask c : Nat) :
    c ∈ support bound mask ↔ c < bound ∧ mask.testBit c := by simp [support]

theorem noDuplicates (bound mask : Nat) : (support bound mask).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem small {d n c : Nat} (possible : Can d n c) : c < d^d := by
  obtain ⟨xs,ok,_,rfl⟩ := possible
  exact validTable ok

theorem statesExact (d n c : Nat) : c ∈ states d n ↔ Can d n c := by
  rw [states,supportExact,layer]
  exact and_iff_right_of_imp small

theorem catalogueExact (d n c : Nat) : c ∈ catalogue d n ↔ Seen d n c := by
  rw [catalogue,supportExact,through]
  exact and_iff_right_of_imp (fun ⟨_,_,h⟩ => small h)

end RCompress.Brotli.Segment
