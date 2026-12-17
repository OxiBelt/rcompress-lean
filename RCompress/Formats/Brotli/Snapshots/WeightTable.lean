import RCompress.Formats.Brotli.Snapshots.OrdinalBijection
import RCompress.Formats.Brotli.Snapshots.LinearColumns

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

abbrev Board := Array Row

def extend (rs : Board) (n : Nat) :=
  rs.push (if n < 4 then fast n else (rs[n-1]?.getD (fast 0)).next)

def build (k : Nat) : Board := (List.range k).foldl extend #[]

theorem step (n : Nat) : build (n+1) = extend (build n) n := by
  simp [build,List.range_succ]

theorem height (k : Nat) : (build k).size = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [step,extend,Array.size_push,ih]

theorem stored {j k : Nat} (h : j < k) : (build k)[j]? = some (fast j) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [step,extend,Array.getElem?_push,height]
    by_cases eq : j = k
    · subst j
      rw [ite_eq_left rfl]
      by_cases early : k < 4
      · rw [ite_eq_left early]
      · rw [ite_eq_right early,ih (by omega : k-1 < k),Option.getD_some]
        obtain ⟨r,rfl⟩ : ∃ r, k = r+4 := ⟨k-4,by omega⟩
        rfl
    · rw [ite_eq_right eq,ih (by omega)]

def values (rs : Board) : Table := fun n q =>
  match rs[n]? with
  | some v => Snapshots.read v.cells q
  | none => 0

theorem sound (k : Nat) : Sound (values (build k)) k := by
  intro n h q valid
  rw [values,stored h]
  exact (congrArg (fun xs => Snapshots.read xs q) (fastEq n).symm).trans (countsEq n valid)

theorem usable {xs : Bytes} {k : Nat} (fit : xs.length ≤ k) {q : State} (v : Valid q) :
    let t := values (build k)
    unrank t xs.length q (rank t q xs) = some (observe q xs) :=
  roundtrip (descend (sound k) fit) v

end Ordinal

end RCompress.Brotli.Snapshots
