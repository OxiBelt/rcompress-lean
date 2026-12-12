import RCompress.Core.Reservoir

namespace RCompress.Wire

def sequential (a b : Nat) (bs : Bits) : Option (Nat × Nat × Bits) := do
  let (x, rest) ← readLow a bs
  let (y, tail) ← readLow b rest
  return (x, y, tail)

def joined (a b : Nat) (bs : Bits) : Option (Nat × Nat × Bits) :=
  (readLow (a+b) bs).map fun (z, tail) => (z % 2^a, z / 2^a, tail)

theorem read_enough {bs : Bits} {w : Nat} (ok : w ≤ bs.length) :
    readLow w bs = some (value (bs.take w), bs.drop w) := by
  simpa using Reservoir.read_append _ [] ok

theorem join_equiv (a b : Nat) (bs : Bits) : joined a b bs = sequential a b bs := by
  by_cases ok : a+b ≤ bs.length
  · have first : a ≤ bs.length := by omega
    have second : b ≤ (bs.drop a).length := by rw [List.length_drop]; omega
    have len : (bs.take a).length = a := by simp [Nat.min_eq_left first]
    have bound : value (bs.take a) < 2^a := by simpa only [len] using value_bound (bs.take a)
    simp [joined, sequential, read_enough ok, read_enough first, read_enough second,
      List.take_add, value_append, Nat.min_eq_left first, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt bound, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt bound, List.drop_drop]
  · rw [joined, Reservoir.read_short bs (show bs.length < a+b by omega)]
    by_cases first : a ≤ bs.length
    · have second : (bs.drop a).length < b := by rw [List.length_drop]; omega
      simp [sequential, read_enough first, Reservoir.read_short _ second]
    · simp [sequential, Reservoir.read_short bs (show bs.length < a by omega)]

/-- For a minimally refilled byte reservoir, grouping adjacent requests
    neither increases nor reduces the number of input bytes read. -/
theorem bytes_invariant (a b k : Nat) :
    let m := Reservoir.needed a k
    m + Reservoir.needed b (k + 8*m - a) = Reservoir.needed (a+b) k := by
  unfold Reservoir.needed
  omega

end RCompress.Wire
