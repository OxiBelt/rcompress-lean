import RCompress.Prefix.ProfileSlice
import RCompress.Prefix.ProfileDirect

namespace RCompress.PrefixCode.Threshold.Slice
open Enumerate

def price (r b x : Nat) := prefixSum (fun i => count r i (b-i)) x

variable {B j s b x p : Nat}

theorem tree (ok : Reach j s x) (budget : s+x ≤ B) (r : Nat) :
    price r (B-s) (x+1) ≤ count (r+j+1) 1 B := by
  induction ok generalizing r with
  | root hi =>
    rw [Nat.sub_zero,Nat.add_zero,count]
    exact monotone (by omega)
  | @step j s p x earlier cap ih =>
    have prev := ih (by omega) (r+1)
    rw [price,prefixSum,show r+1+j+1 = r+(j+1)+1 by omega] at prev
    have le : price r (B-(s+p)) (x+1) ≤ count (r+1) p (B-(s+p)) := by
      rw [count]
      exact monotone (by omega)
    rw [Nat.sub_sub] at prev
    omega

theorem bound (ready : Ready B j b x) (r : Nat) :
    price r b x ≤ count (r+j+1) 1 B := by
  obtain ⟨le,cap,ok⟩ := ready
  have h := tree (B := B) ok (by omega) r
  rw [Nat.sub_sub_self le] at h
  exact Nat.le_trans (monotone (Nat.le_succ _)) h

theorem full_bits (ready : Ready 254 j b x) (le : j ≤ 9) : price (9-j) b x < 2^36 := by
  have h := bound ready (9-j)
  rw [show 9-j+j+1 = 10 by omega,Series.cardinal] at h
  omega

theorem direct_bits (ready : Ready 127 j b x) (le : j ≤ 9) : price (9-j) b x < 2^32 := by
  have h := bound ready (9-j)
  rw [show 9-j+j+1 = 10 by omega,Series.direct_count] at h
  omega

end RCompress.PrefixCode.Threshold.Slice
