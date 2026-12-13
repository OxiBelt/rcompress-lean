import RCompress.Algorithms.CopyCycles
import RCompress.Checksum.Adler

namespace RCompress.Adler

def triangle (q : Nat) := q*(q+1)/2

theorem twice (q : Nat) : 2*triangle q = q*(q+1) := by
  have even : q*(q+1)%2 = 0 := by
    rw [Nat.mul_mod]
    by_cases h : q%2=0
    · simp [h]
    · have z : (q+1)%2 = 0 := by omega
      simp [z]
  rw [triangle,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)]

theorem stepTri (q : Nat) : triangle (q+1) = triangle q + (q+1) := by
  have h := twice (q+1)
  rw [Nat.mul_succ (q+1),Nat.succ_mul q (q+1)] at h
  have := twice q
  omega

def gain (s : Pair) (xs : Bytes) : Pair :=
  let t := raw zero xs
  ⟨t.a,t.b+xs.length*s.a⟩

def advance (s delta : Pair) (q moments : Nat) : Pair :=
  ⟨s.a+(q+1)*delta.a,s.b+(q+1)*delta.b+moments*delta.a⟩

theorem allCycles (s : Pair) (xs : Bytes) (q : Nat) :
    raw (raw s xs) (LZ.cycles xs q) =
      advance s (gain s xs) q (xs.length*triangle q) := by
  induction q with
  | zero =>
    rw [LZ.cycles,show ∀ t, raw t [] = t from fun _ => rfl,combine_raw s]
    simp [advance,gain,combine,triangle,Nat.add_assoc]
  | succ q ih =>
    rw [LZ.cycles,raw_append,ih,combine_raw (advance ..),stepTri]
    simp only [gain,advance,combine]
    congr 1 <;> grind

def weight (d q r : Nat) := r*(q+1)+d*triangle q

theorem residual (s : Pair) (xs ys : Bytes) (q : Nat) :
    raw (raw s xs) (LZ.cycles xs q ++ ys) =
      advance (raw s ys) (gain s xs) q (weight xs.length q ys.length) := by
  rw [raw_append,allCycles,combine_raw (advance ..),combine_raw s ys]
  simp only [advance,combine,weight]
  congr 1 <;> grind

end RCompress.Adler
