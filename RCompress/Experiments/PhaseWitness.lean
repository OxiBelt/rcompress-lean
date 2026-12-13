import RCompress.Cost.FrontierWork
import RCompress.Cost.WeightOptimum

namespace RCompress.Zstd.FSE.Sparse.Witness
open Huffman

/-- Reorder the charged weights of the observed depth-eleven example.
    The two state-only entries and the omitted final leaf are explicit here. -/
def charged :=
  List.replicate 14 0 ++ List.replicate 185 1 ++ List.replicate 41 2 ++
    List.replicate 5 3 ++ [6,7,8,9,9,11]

def stream := charged ++ [0,0]

def frequencies : List Nat := [14,185,41,5,0,0,1,1,1,2,0,1]

def events := frequencies.map fun i => Demand.mk i (decide (0 < i))

def tags : Nat → List Nat
  | 0 => [2,4,3,5,5,4,6,7]
  | 1 => [2,5,3,4,5,4,6,7]
  | 2 => [2,6,4,3,5,4,6,5]
  | 3 => [4,5,2,3,5,4,6,7]
  | 4 => [4,6,2,3,5,4,6,5]
  | 5 => [4,4,3,4,3,3,6,7]
  | 6 => [5,5,3,3,3,3,6,7]
  | _ => [5,6,3,3,3,3,6,5]

theorem tree : Complete stream ((stream ++ [1]).map (asWidth 11)) 11 := by
  have mass : Huffman.total stream = 2047 := by decide +kernel
  have len : stream.length = 253 := by decide +kernel
  have upper : (stream ++ [1]).all (· ≤ 11) = true := by decide +kernel
  exact ⟨by decide,by decide,by omega,by omega,by omega,1,by decide,by omega,
    by simpa only [List.all_eq_true,decide_eq_true_eq] using upper,
    List.mem_append_right _ List.mem_cons_self,rfl⟩

deriving instance DecidableEq for Demand

set_option maxRecDepth 4096 in
theorem actual : wants stream = events := by
  have eq : Dyadic.charged stream = charged := by
    rw [Dyadic.charged,stream,List.length_append,show [0,0].length = 2 from rfl,
      Nat.add_sub_cancel,List.take_left]
  rw [wants,eq]
  decide +kernel

def entry (i : Nat) := assess 6 (events.drop 4) (tags i)

theorem prices : ∀ i : Fin 8,
    (entry i).total = 38 ∧ (entry i).run = 0 ∧ (entry i).head = 25+i.val ∧
    (entry i).body = 27-i.val := by decide +kernel

theorem feasible (i : Fin 8) : Feasible 6 (wants stream) ([4,2,4,5] ++ tags i) := by
  have support : ∀ j : Fin 8, (tags j).length = 8 ∧
      (tags j).all (fun k => 0 < k && k ≤ 7) = true := by decide +kernel
  have all := support i
  rw [actual]
  constructor
  · have legal {xs : List Nat} {es : List Demand} (eq : xs.length = es.length)
        (ok : ∀ k ∈ xs, 0 < k ∧ k ≤ 7) : Admissible 6 es xs := by
      induction xs generalizing es with
      | nil =>
        obtain rfl := List.length_eq_zero_iff.mp eq.symm
        exact .empty
      | cons k ks ih =>
        cases es with
        | nil => simp at eq
        | cons e es =>
          obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
          exact .live head.1 head.2 (ih (by simpa using eq) tail)
    have valid : ∀ k ∈ tags i, 0 < k ∧ k ≤ 7 := by simpa using all.2
    exact legal (by rw [List.length_append,all.1];rfl) (by
      rw [List.forall_mem_append]
      exact ⟨by simp,valid⟩)
  · have mass6 : ∀ j : Fin 8, mass 6 ([4,2,4,5] ++ tags j) = 64 := by decide +kernel
    exact mass6 i

/-- A different mass-26 prefix fills the normalized table but gives
    the most frequent value four bits, overflowing the seven-bit size. -/
theorem oversize : ∀ i : Fin 8,
    mass 6 ([2,4,4,5] ++ tags i) = 64 ∧
    128 ≤ Sparse.bytes 6 events ([2,4,4,5] ++ tags i) := by decide +kernel

theorem representable (i : Fin 8) :
    ∃ bytes, Rival stream bytes ∧ bytes.length ≤ 100 := by
  let ks := [4,2,4,5] ++ tags i
  have calcPrice : ∀ j : Fin 8, Sparse.bytes 6 events ([4,2,4,5] ++ tags j) < 100 :=
    by decide +kernel
  have size : Sparse.bytes 6 (wants stream) ks < 100 := by rw [actual];exact calcPrice i
  have valid := feasible i
  have live := (Dyadic.mass_limit tree).1
  have scope : 5 ≤ 6 ∧ 6 ≤ 6 := by decide
  have n : stream.length = 253 := by decide +kernel
  obtain ⟨xs,hit,_,sz⟩ := written valid scope live (by omega) tree.2.2.1
    (Nat.lt_trans size (by decide : 100 < 128))
  refine ⟨xs,compressed valid scope tree.2.2.1 hit,?_⟩
  rw [sz,Nat.add_comm];exact size

theorem incompatible (i j : Fin 8) (ne : i ≠ j) : ¬ Dominates (entry i) (entry j) := by
  have a := prices i
  have b := prices j
  have apart : i.val ≠ j.val := fun e => ne (Fin.ext e)
  intro h
  have small := h.2.2
  unfold better totalBits extra at small
  omega

end RCompress.Zstd.FSE.Sparse.Witness
