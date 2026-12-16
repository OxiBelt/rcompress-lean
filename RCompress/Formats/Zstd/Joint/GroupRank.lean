import RCompress.Formats.Zstd.Joint.LayoutRegion

namespace RCompress.Zstd.Joined.Stored.Compact.Layout.Fields
open Radix

def volume (b : Fields) := b.phase * (b.run * (b.seq * b.lit))

def rank (b x : Fields) :=
  join b.phase x.phase (join b.run x.run (join b.seq x.seq x.lit))

def decode (b : Fields) (n : Nat) : Fields :=
  let q := n/b.phase
  let r := q/b.run
  ⟨n%b.phase,q%b.run,r%b.seq,r/b.seq⟩

variable {b x : Fields} {n : Nat}

theorem inside (ok : x.Fits b) : b.rank x < b.volume :=
  Radix.safe ok.1 (Radix.safe ok.2.1 (Radix.safe ok.2.2.1 ok.2.2.2))

theorem inverse (ok : x.Fits b) : b.decode (b.rank x) = x := by
  simp only [rank,decode,low ok.1,high ok.1,low ok.2.1,high ok.2.1,
    low ok.2.2.1,high ok.2.2.1]

theorem step {n a m : Nat} (fit : n < a*m) : n%a < a ∧ n/a < m := by
  have live : 0 < a := by
    by_cases ok : 0 < a
    · exact ok
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_not_gt ok),Nat.zero_mul] at fit
    omega
  rw [Nat.mul_comm] at fit
  exact ⟨Nat.mod_lt n live,(Nat.div_lt_iff_lt_mul live).mpr fit⟩

theorem valid (fit : n < b.volume) : (b.decode n).Fits b := by
  obtain ⟨a,tail⟩ := step fit
  obtain ⟨p,rest⟩ := step tail
  exact ⟨a,p,step rest⟩

theorem full (b : Fields) (n : Nat) : b.rank (b.decode n) = n := by
  simp only [rank,decode,join,Nat.mod_add_div]

theorem separates {y : Fields} (first : x.Fits b) (other : y.Fits b) :
    b.rank x = b.rank y ↔ x = y := by
  constructor
  · intro eq
    exact (inverse first).symm.trans ((congrArg b.decode eq).trans (inverse other))
  · exact congrArg b.rank

end RCompress.Zstd.Joined.Stored.Compact.Layout.Fields
