import RCompress.Core.Cost
import RCompress.Oracle.Paths

/-!
A deliberately direct optimum oracle. Search every legal parse before
applying the price. The price may depend on the entire token stream.
-/
namespace RCompress

deriving instance ReflBEq, LawfulBEq for Cost

/-- Quadratic all-pairs comparison on distinct costs. -/
def frontier (xs : List Cost) : List Cost :=
  let ys := xs.eraseDups
  ys.filter fun x => ys.all fun y => decide (y.NoWorse x → y = x)

theorem mem_frontier {xs : List Cost} {c : Cost} :
    c ∈ frontier xs ↔ Cost.Efficient (· ∈ xs) c := by
  simp only [frontier, Cost.Efficient, List.all_eq_true, List.mem_filter,
    List.mem_eraseDups, decide_eq_true_eq]

namespace LZ

variable {p : Limits} {h s : Bytes} {ts : List Token} {c : Cost}

def best (p : Limits) (h s : Bytes) (price : List Token → Nat) : List Token :=
  (enumerate p h s).minOn price (enumerate_nonempty p h s)

theorem best_valid (p : Limits) (h s : Bytes) (price : List Token → Nat) :
    Expands p h (best p h s price) s :=
  mem_enumerate.mp List.minOn_mem

theorem best_min (price : List Token → Nat) (valid : Expands p h ts s) :
    price (best p h s price) ≤ price ts :=
  List.apply_minOn_le_of_mem (mem_enumerate.mpr valid)

theorem best_roundtrip (p : Limits) (h s : Bytes) (price : List Token → Nat) :
    decode p h (best p h s price) = some s :=
  decode_iff.mpr (best_valid ..)

def Attainable (p : Limits) (h s : Bytes) (score : List Token → Cost) (c : Cost) : Prop :=
  ∃ ts, Expands p h ts s ∧ score ts = c

def oracle (p : Limits) (h s : Bytes) (score : List Token → Cost) : List Cost :=
  frontier ((enumerate p h s).map score)

theorem oracle_exact {score : List Token → Cost} :
    c ∈ oracle p h s score ↔ Cost.Efficient (Attainable p h s score) c := by
  simp only [oracle, mem_frontier, Cost.Efficient, List.mem_map, mem_enumerate, Attainable]

/-- A compositional price is an extra assumption used by later optimizations. -/
def bill (charge : Token → Cost) : List Token → Cost
  | [] => .zero
  | t :: ts => (charge t).thenDo (bill charge ts)

theorem bill_append (charge : Token → Cost) (xs ys : List Token) :
    bill charge (xs ++ ys) = (bill charge xs).thenDo (bill charge ys) := by
  induction xs <;> simp [bill, Cost.then_assoc, *]

theorem flatMap_bound {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (bound : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hx := bound x (by simp)
    have ht := ih fun y hy => bound _ (by simp [hy])
    omega

theorem edges_bound {ds : SelectDistances} {cap : Nat}
    (bound : ∀ n, 0 < n → n ≤ min p.maxLength s.length → (ds h s n).length ≤ cap) :
    (edges p ds h s).length ≤ 1 + min p.maxLength s.length * cap := by
  unfold edges
  rw [List.length_append, List.length_map, List.length_take]
  apply Nat.add_le_add (Nat.min_le_left ..)
  have len : (through (min p.maxLength s.length)).length = min p.maxLength s.length :=
    List.length_range'
  conv => rhs; lhs; rw [← len]
  apply flatMap_bound
  intro n mem
  rw [List.length_map]
  exact bound n (mem_through.mp mem).1 (mem_through.mp mem).2

theorem full_bound (p : Limits) (h s : Bytes) :
    (full p h s).length ≤ 1 + p.maxLength * p.window := by
  apply Nat.le_trans (edges_bound (ds := distances p) (cap := p.window) (h := h) (s := s)
    (p := p) ?_)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.min_le_left ..)) _
  · intro n _ _
    exact Nat.le_trans (List.length_filter_le ..)
      (by simp only [through, List.length_range']; omega)

theorem paths_bound (p : Limits) (h s : Bytes) (fuel : Nat) :
    (paths (full p) h s fuel).length ≤ (1 + p.maxLength * p.window)^fuel := by
  induction fuel generalizing h s with
  | zero => by_cases e : s = [] <;> simp [paths, stop, e]
  | succ fuel ih =>
    by_cases e : s = []
    · simp [e, paths, full, edges, through, stop]
      exact Nat.one_le_pow _ _ (by omega)
    · rw [paths, show stop s = [] by simp [stop, e], List.nil_append, Nat.pow_succ']
      refine Nat.le_trans (flatMap_bound _ _ _ ?_) (Nat.mul_le_mul_right _ (full_bound ..))
      intro t _
      rw [List.length_map]
      exact ih _ _

theorem enumerate_bound (p : Limits) (h s : Bytes) :
    (enumerate p h s).length ≤ (1 + p.maxLength * p.window)^s.length :=
  paths_bound ..

end LZ
end RCompress
