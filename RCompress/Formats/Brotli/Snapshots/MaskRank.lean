import RCompress.Formats.Brotli.Snapshots.IndexedLanguage

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

/-- The remaining length is threaded explicitly so a linked source
    needs only a single length pass. -/
def number (t : Table) : Nat → State → Bytes → Nat
  | 0, _, _ => 0
  | _+1, _, [] => 0
  | n+1, q, x::xs =>
    let r := child n q (Joint.tag x)
    lower (t n) r (edges n q) + number t n r xs

def rank (t : Table) (q : State) (xs : Bytes) := number t xs.length q xs

theorem stepRank (t : Table) (q : State) (x : UInt8) (xs : Bytes) :
    rank t q (x::xs) =
      let r := child xs.length q (Joint.tag x)
      lower (t xs.length) r (edges xs.length q) + rank t r xs := rfl

variable {t : Table} {q : State} {xs : Bytes}

theorem points (ok : Sound t xs.length) (valid : Valid q) :
    (language xs.length q)[rank t q xs]? = some (observe q xs) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    have e := complete q xs.length x
    have hit := ih (descend ok (Nat.le_succ _)) (reachable valid e)
    have bound := (List.getElem?_eq_some_iff.mp hit).choose
    rw [List.length_cons,cons,stepRank]
    rw [byRank ok valid e bound,hit]
    rfl

theorem fit (ok : Sound t xs.length) (valid : Valid q) :
    rank t q xs < mass xs.length q :=
  (List.getElem?_eq_some_iff.mp (points ok valid)).choose

theorem rankEq (ok : Sound t xs.length) (valid : Valid q) :
    rank t q xs = (language xs.length q).idxOf (observe q xs) := by
  obtain ⟨h,e⟩ := List.getElem?_eq_some_iff.mp (points ok valid)
  rw [←e,(distinct ..).idxOf_getElem _ h]

theorem congruent {ys : Bytes} (ok : Sound t xs.length) (valid : Valid q) (len : xs.length = ys.length) :
    rank t q xs = rank t q ys ↔ observe q xs = observe q ys := by
  have ok' : Sound t ys.length := len ▸ ok
  have a := points ok valid
  have b := points ok' valid
  rw [←len] at b
  constructor
  · intro eq;rw [eq,b] at a;exact (Option.some.inj a).symm
  · intro eq
    apply (List.Nodup.getElem?_inj (fit ok valid) (distinct ..)).mp
    rw [a,b,eq]

end Ordinal

end RCompress.Brotli.Snapshots
