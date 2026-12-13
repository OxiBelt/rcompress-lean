import RCompress.Algorithms.AdlerGrowth
import RCompress.Checksum.PrefixLaw

namespace RCompress.Adler

/-- Subtract two reduced components without negative intermediates. -/
def difference (y x : Nat) := if y < x then y+modulus-x else y-x

theorem after (a b : Nat) :
    difference ((a+b)%modulus) (a%modulus) = b%modulus := by
  unfold difference modulus
  split <;> omega

def diff (s t : Pair) := Pair.mk (difference t.a s.a) (difference t.b s.b)

theorem delta (s : Pair) (xs : Bytes) :
    diff (reduce s) (reduce (raw s xs)) = reduce (gain s xs) := by
  rw [combine_raw s xs]
  simp only [combine,reduce,diff,gain,Nat.add_assoc,after]

theorem normalized (s t : Pair) (q w : Nat) :
    reduce (advance (reduce s) (reduce t) q w) = reduce (advance s t q w) := by
  have move (a b k : Nat) : (a%modulus + k*(b%modulus)) % modulus =
      (a+k*b) % modulus := by
    rw [Nat.mod_add_mod,← Nat.add_mod_mod,Nat.mul_mod_mod,Nat.add_mod_mod]
  simp only [advance,reduce,move]
  congr 1
  rw [← Nat.mod_add_mod,move,← Nat.mod_add_mod,move,Nat.mod_add_mod]

def directly (d n : Nat) (p s y : Pair) :=
  reduce (advance y (diff p s) (n/d) (weight d (n/d) (n%d)))

def planner : LZ.Updates Pair := ⟨step,directly⟩

theorem exact : LZ.Preserves planner (run start) := by
  constructor
  · intro h x;rw [run_append];rfl
  · intro h xs n pos
    have eq (zs : Bytes) : run start zs = reduce (raw start zs) := (defer start _).symm
    rw [LZ.spell h xs pos]
    simp only [planner,directly,eq]
    rw [raw_append start (h++xs),raw_append start h xs,raw_append start h (xs.take _),
      delta,normalized,residual,List.length_take,Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt n pos))]

end RCompress.Adler
