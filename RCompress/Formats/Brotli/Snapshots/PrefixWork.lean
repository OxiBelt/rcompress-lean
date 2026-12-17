import RCompress.Formats.Brotli.Snapshots.DeferredRejection

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

def skipped (r : State) (rs : List State) := lower (fun _ => 1) r rs

def probes (r : State) (rs : List State) := min (skipped r rs+1) (rs.length-1)

theorem prefixTests {w : Weight} {r : State} {j : Nat} {rs : List State}
    (inList : r ∈ rs) (small : j < w r) :
    skipped r rs < rs.length ∧
    inspections w rs (lower w r rs+j) = skipped r rs+1 ∧
    (defer w rs (lower w r rs+j)).1 = some (r,j) := by
  unfold skipped
  induction rs with
  | nil => contradiction
  | cons t ts ih =>
    by_cases eq : r = t
    · subst t
      simp only [List.length_cons,lower,↓reduceIte,Nat.zero_add,inspections,defer]
      by_cases h : ts = [] <;> simp [h,small]
    · have mem := (List.mem_cons.mp inList).resolve_left eq
      have tail := ih mem
      have ne : ts ≠ [] := List.ne_nil_of_mem mem
      have big : ¬w t + lower w r ts + j < w t := by omega
      have rem : w t + lower w r ts + j - w t = lower w r ts + j := by omega
      simp only [List.length_cons,lower,ite_eq_right eq,inspections,defer,
        ite_eq_right ne,ite_eq_right big,rem,tail.2.1,tail.2.2]
      exact ⟨by omega,by omega,trivial⟩

theorem follow {w : Weight} {r : State} {j : Nat} {rs : List State}
    (inList : r ∈ rs) (small : j < w r) :
    defer w rs (lower w r rs+j) = (some (r,j),probes r rs) := by
  obtain ⟨_,cost,pick⟩ := prefixTests inList small
  apply Prod.ext
  · exact pick
  · rw [(saving ..).2,cost];rfl

/-- Logical weight loads for forming a rank and recovering its flags. -/
def costs : Nat → State → Bytes → Nat × Nat
  | 0, _, _ => (0,0)
  | _+1, _, [] => (0,0)
  | n+1, q, x::xs =>
    let r := child n q (Joint.tag x)
    let rest := costs n r xs
    (skipped r (edges n q)+rest.1,probes r (edges n q)+rest.2)

theorem charged {t : Table} {xs : Bytes} {q : State} (ok : Sound t xs.length) (v : Valid q) :
    (traverse t xs.length q (rank t q xs)).2 = (costs xs.length q xs).2 := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    have e := complete q xs.length x
    have v' := reachable v e
    have sub := descend ok (Nat.le_succ xs.length)
    have lt := fit sub v'
    have bound := ok xs.length (Nat.lt_succ_self _) _ v'
    rw [←bound] at lt
    simp only [List.length_cons,traverse,stepRank,follow e lt,costs,ih sub v']

end Ordinal

end RCompress.Brotli.Snapshots
