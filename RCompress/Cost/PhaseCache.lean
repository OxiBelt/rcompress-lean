import Std

/-!
A cache trace records the slots immediately before each request.
A policy may see the whole future, discard any slots and bypass on a miss.
Only the current request can add a new entry. Prices are misses.
-/
namespace RCompress.PhaseCache

abbrev Trace := Nat → List Nat

structure Legal (p k : Nat) (c : Trace) : Prop where
  empty : c 0 = []
  bound : ∀ i, (c i).length ≤ k
  step : ∀ i, c (i+1) ⊆ i%p :: c i

def served (c : Trace) (p s n : Nat) :=
  (List.range n).filter fun i => (s+i)%p ∈ c (s+i)

def hits (c : Trace) (p s n : Nat) := (served c p s n).length

theorem append (c : Trace) (p s n m : Nat) :
    hits c p s (n+m) = hits c p s n + hits c p (s+n) m := by
  simp only [hits,served,List.range_add,List.filter_append,List.filter_map,List.length_append,
    List.length_map,Function.comp_def,Nat.add_assoc]

variable {p k n i j t : Nat} {c : Trace}

theorem Legal.initial (ok : Legal p k c) (ij : i ≤ j) (short : j < p)
    (haveJ : j ∈ c (p*t+i)) : j ∈ c (p*t) := by
  induction i with
  | zero => exact haveJ
  | succ i ih =>
    rw [← Nat.add_assoc] at haveJ
    have mem := ok.step (p*t+i) haveJ
    rw [List.mem_cons,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega : i < p)] at mem
    exact ih (by omega) (mem.resolve_left (by omega))

theorem Legal.subset (ok : Legal p k c) (short : n ≤ p) (t : Nat) :
    served c p (p*t) n ⊆ c (p*t) := by
  intro i mem
  simp only [served,List.mem_filter,List.mem_range,decide_eq_true_eq] at mem
  have h : i < p := by omega
  rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt h] at mem
  exact ok.initial (Nat.le_refl i) h mem.2

theorem Legal.limit (ok : Legal p k c) (short : n ≤ p) (t : Nat) :
    hits c p (p*t) n ≤ min k n := by
  have sub : served c p (p*t) n ⊆ c (p*t) := ok.subset short t
  have unique : (served c p (p*t) n).Nodup := List.nodup_range.sublist List.filter_sublist
  refine Nat.le_min.mpr ⟨Nat.le_trans (unique.length_le_of_subset sub) (ok.bound _),?_⟩
  simpa only [hits,served,List.length_range] using
    (List.length_filter_le (fun i => decide ((p*t+i)%p ∈ c (p*t+i))) (List.range n))

theorem Legal.cold (ok : Legal p k c) (short : n ≤ p) :
    hits c p 0 n = 0 := by
  have sub := ok.subset short 0
  simp only [Nat.mul_zero,ok.empty] at sub
  exact List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr fun a mem =>
    List.not_mem_nil (sub mem))

end RCompress.PhaseCache
