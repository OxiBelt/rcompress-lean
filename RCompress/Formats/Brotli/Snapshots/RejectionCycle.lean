import RCompress.Formats.Brotli.Snapshots.EdgeRejection
import RCompress.Formats.Brotli.Snapshots.LinearColumns
import RCompress.Formats.Brotli.Snapshots.ExactCardinality

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

namespace Peak

def runLast : Nat → State → Nat × State
  | 0, q => (0,q)
  | k+1, q =>
    let rs := edges 3 q
    let out := runLast k (last rs)
    (rs.length-1 + out.1,out.2)

theorem skip {n : Nat} (long : 3 ≤ n) (k : Nat) {q : State} (v : Valid q) :
    excess (n+k) q = (runLast k q).1 + excess n (runLast k q).2 := by
  induction k generalizing q with
  | zero => simp [runLast]
  | succ k ih =>
    have ok := reachable v (lastMem (branch 3 q).1)
    rw [Nat.add_succ,excess,steady (by omega : 3 ≤ n+k) v]
    simp only [runLast,ih ok,Nat.add_assoc]

theorem period (n : Nat) : excess (n+9) (0,0) = 14 + excess n (0,0) := by
  by_cases long : 3 ≤ n
  · have cycle : runLast 9 (0,0) = (14,(0,0)) := by decide +kernel
    rw [skip long 9 ⟨by decide,by decide⟩,cycle]
  · have early : ∀ i : Fin 3, excess (i.val+9) (0,0) = 14 + excess i.val (0,0) :=
      by decide +kernel
    exact early ⟨n,by omega⟩

def rejection (n : Nat) :=
  14*(n/9) + ([0,0,2,4,6,8,9,10,12] : List Nat)[n%9]?.getD 0

theorem closed (n : Nat) : excess n (0,0) = rejection n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases low : n < 9
    · have small : ∀ i : Fin 9, excess i.val (0,0) = rejection i.val := by decide +kernel
      exact small ⟨n,low⟩
    · obtain ⟨k,rfl⟩ : ∃ k, n = k+9 := ⟨n-9,by omega⟩
      rw [period,ih _ (by omega : k < k+9)]
      unfold rejection
      rw [Nat.add_mod_right]
      omega

theorem anyExcess {t : Table} {i : Nat} (ok : Sound t 31) (over : 4063779142687 ≤ i) :
    traverse t 31 (0,0) i = (none,48) := by
  have v : Valid (0,0) := ⟨by decide,by decide⟩
  rw [←initial] at over
  exact Prod.ext ((exactDomain ok v _).mpr over)
    ((late ok v over).trans ((closed 31).trans (by decide +kernel)))

end Peak

end Ordinal

end RCompress.Brotli.Snapshots
