import RCompress.Formats.Brotli.Snapshots.MaskRank

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

def unrank (t : Table) : Nat → State → Nat → Option Pair
  | 0, _, i => if i = 0 then some ([],[]) else none
  | n+1, q, i => do
    let (r,j) ← locate (t n) (edges n q) i
    let p ← unrank t n r j
    return emit q p

variable {t : Table} {n : Nat} {q : State}

theorem unrankEq (ok : Sound t n) (valid : Valid q) (i : Nat) :
    unrank t n q i = (language n q)[i]? := by
  induction n generalizing q i with
  | zero => cases i <;> rfl
  | succ n ih =>
    rw [unrank,unroll ok valid]
    cases h : locate (t n) (edges n q) i with
    | none => rfl
    | some z =>
      obtain ⟨r,j⟩ := z
      have edge := (position (unique ..) h).1
      simp only [Option.bind_eq_bind,Option.bind_some,
        ih (descend ok (Nat.le_succ _)) (reachable valid edge)]
      cases (language n r)[j]? <;> rfl

theorem outside (ok : Sound t n) (valid : Valid q) (i : Nat) :
    unrank t n q i = none ↔ mass n q ≤ i := by
  rw [unrankEq ok valid]
  simp [mass]

theorem correct (ok : Sound t n) (valid : Valid q) {i : Nat} {p : Pair}
    (got : unrank t n q i = some p) : Possible n q p :=
  (mem_iff ..).mp (List.mem_of_getElem? ((unrankEq ok valid i).symm.trans got))

theorem roundtrip {xs : Bytes} (ok : Sound t xs.length) (valid : Valid q) :
    unrank t xs.length q (rank t q xs) = some (observe q xs) :=
  (unrankEq ok valid _).trans (points ok valid)

end Ordinal

end RCompress.Brotli.Snapshots
