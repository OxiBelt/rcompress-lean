import RCompress.Formats.Brotli.Snapshots.Intervals
import RCompress.Formats.Brotli.Snapshots.CountGrid

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

abbrev Table := Nat → Weight

def Sound (t : Table) (bound : Nat) :=
  ∀ n, n < bound → ∀ r, Valid r → t n r = mass n r

variable {t : Table} {bound n : Nat} {q : State}

theorem descend (ok : Sound t bound) (h : n ≤ bound) : Sound t n :=
  fun k lt => ok k (Nat.lt_of_lt_of_le lt h)

theorem roomEq (ok : Sound t (n+1)) (valid : Valid q) :
    size (t n) (edges n q) = mass (n+1) q := by
  rw [advance,size]
  apply congrArg (List.sum (α := Nat))
  exact List.map_congr_left fun r h => ok n (Nat.lt_succ_self _) r (reachable valid h)

theorem indexed (n : Nat) (q : State) (rs : List State) (i : Nat) (w : Weight)
    (good : ∀ r ∈ rs, w r = mass n r) :
    (rs.flatMap (fun r => (language n r).map (emit q)))[i]? =
      (locate w rs i).bind (fun z => ((language n z.1)[z.2]?).map (emit q)) := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    have head : w r = (language n r).length := good _ List.mem_cons_self
    have tail : ∀ s ∈ rs, w s = mass n s := fun s h => good s (List.mem_cons_of_mem _ h)
    rw [List.flatMap_cons,List.getElem?_append,List.length_map,locate,head]
    split
    · exact List.getElem?_map
    · exact ih _ tail

theorem unroll (ok : Sound t (n+1)) (valid : Valid q) (i : Nat) :
    (language (n+1) q)[i]? =
      (locate (t n) (edges n q) i).bind
        (fun z => ((language n z.1)[z.2]?).map (emit q)) := by
  rw [language]
  exact indexed n q _ i _ (fun r h => ok n (Nat.lt_succ_self _) _ (reachable valid h))

theorem byRank (ok : Sound t (n+1)) (valid : Valid q) {r : State}
    (edge : r ∈ edges n q) {j : Nat} (small : j < mass n r) :
    (language (n+1) q)[lower (t n) r (edges n q) + j]? =
      ((language n r)[j]?).map (emit q) := by
  have h : j < t n r := by rwa [ok n (Nat.lt_succ_self _) r (reachable valid edge)]
  rw [unroll ok valid,(room edge h).2]
  rfl

end Ordinal

end RCompress.Brotli.Snapshots
