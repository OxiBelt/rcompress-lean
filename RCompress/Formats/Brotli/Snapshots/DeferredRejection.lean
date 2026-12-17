import RCompress.Formats.Brotli.Snapshots.ImplicitLast
import RCompress.Formats.Brotli.Snapshots.MaskUnrank

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

theorem chosen {w : Weight} {rs : List State} {i j : Nat} {r : State}
    (h : (defer w rs i).1 = some (r,j)) : r ∈ rs := by
  induction rs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    rw [defer] at h
    by_cases e : xs = []
    · rw [ite_eq_left e] at h
      cases h
      exact List.mem_cons_self
    · rw [ite_eq_right e] at h
      dsimp only at h
      split at h
      · cases h;exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- Propagate the residual to the end. A zero-length suffix contains
    exactly one word, so a nonzero residual is rejected there. -/
def traverse (t : Table) : Nat → State → Nat → Option Pair × Nat
  | 0, _, i => (if i = 0 then some ([],[]) else none,0)
  | n+1, q, i =>
    let choice := defer (t n) (edges n q) i
    match choice.1 with
    | none => (none,choice.2)
    | some (r,j) =>
      let rest := traverse t n r j
      (rest.1.map (emit q),choice.2+rest.2)

theorem refinement {n : Nat} {t : Table} {q : State} (ok : Sound t n)
    (valid : Valid q) (i : Nat) : (traverse t n q i).1 = unrank t n q i := by
  induction n generalizing q i with
  | zero => rfl
  | succ n ih =>
    have sub := descend ok (Nat.le_succ n)
    let f := fun z : State × Nat => (unrank t n z.1 z.2).map (emit q)
    have ends (r : State) (mem : r ∈ edges n q) (j : Nat) (late : t n r ≤ j) :
        f (r,j) = none := by
      have v := reachable valid mem
      rw [ok n (Nat.lt_succ_self _) r v] at late
      simp [f,(outside sub v j).mpr late]
    have step : unrank t (n+1) q i = (locate (t n) (edges n q) i).bind f := by
      rw [unrank]
      cases locate (t n) (edges n q) i with
      | none => rfl
      | some z =>
        obtain ⟨r,j⟩ := z
        simp only [f,Option.bind_eq_bind,Option.bind_some]
        cases unrank t n r j <;> rfl
    rw [traverse,step,←continueEq _ _ _ _ ends]
    cases h : (defer (t n) (edges n q) i).1 with
    | none => rfl
    | some z =>
      obtain ⟨r,j⟩ := z
      simp only [f,Option.bind_some,ih sub (reachable valid (chosen h))]

theorem round {t : Table} {q : State} {xs : Bytes} (ok : Sound t xs.length) (v : Valid q) :
    (traverse t xs.length q (rank t q xs)).1 = some (observe q xs) :=
  (refinement ok v _).trans (roundtrip ok v)

theorem exactDomain {n : Nat} {t : Table} {q : State} (ok : Sound t n)
    (valid : Valid q) (i : Nat) :
    (traverse t n q i).1 = none ↔ mass n q ≤ i := by rw [refinement ok valid,outside ok valid]

end Ordinal

end RCompress.Brotli.Snapshots
