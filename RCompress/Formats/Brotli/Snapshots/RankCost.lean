import RCompress.Formats.Brotli.Snapshots.ExactCardinality
import RCompress.Formats.Brotli.Snapshots.ClosedInverse

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

namespace Peak

def encoding (n : Nat) := min (2*(n-1)) ((5*n-1)/3)

theorem encodeLine (n : Nat) : peak .encoder n (0,0) = encoding n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 9
    · have lo : ∀ x : Fin 9, peak .encoder x.val (0,0) = encoding x.val := by decide +kernel
      exact lo ⟨n,h⟩
    · have lower := ih (n-3) (by omega)
      have grow := three (by omega : 6 ≤ n-3) (0,0) ⟨by decide,by decide⟩
      rw [Nat.sub_add_cancel (by omega : 3 ≤ n),lower] at grow
      unfold encoding at *
      omega

theorem encoderMax (n : Nat) :
    (∀ xs : Bytes, xs.length = n → (costs n (0,0) xs).1 ≤ encoding n) ∧
    (∃ xs : Bytes, xs.length = n ∧ (costs n (0,0) xs).1 = encoding n) := by
  rw [←encodeLine]
  have v : Valid (0,0) := ⟨by decide,by decide⟩
  constructor
  · rintro xs rfl
    exact bounds .encoder xs v
  · exact ⟨_,constructed .encoder _ v⟩

def hard : Bytes := (List.replicate 9 [248,192,65]).flatten ++ [248,224,65,65]

theorem simultaneous :
    hard.length = 31 ∧ costs 31 (0,0) hard = (51,60) ∧
    peak .encoder 31 (0,0) = 51 ∧ peak .decoder 31 (0,0) = 60 := by
  rw [encodeLine,rootLine]
  decide +kernel

theorem actualMaximum {t : Table} (ok : Sound t 31) :
    let i := rank t (0,0) hard
    i < 4063779142687 ∧ traverse t 31 (0,0) i = (some (observe (0,0) hard),60) := by
  have valid : Valid (0,0) := ⟨by decide,by decide⟩
  have h : Sound t hard.length := by rwa [simultaneous.1]
  have lt := fit h valid
  have p := round h valid
  have c := charged h valid
  rw [simultaneous.1,initial] at lt
  rw [simultaneous.1] at p
  rw [simultaneous.1,simultaneous.2.1] at c
  exact ⟨lt,Prod.ext p c⟩

end Peak

end Ordinal

end RCompress.Brotli.Snapshots
