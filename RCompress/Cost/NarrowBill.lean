import RCompress.Prefix.NarrowPrice

namespace RCompress.PrefixCode.Threshold.Slice.Packed
open Wire

def bytes (t : Directory) :=
  (t.toList.map fun line => (line.toList.map fun s => s.bytes.size).sum).sum

def entries (t : Directory) := (t.toList.map Array.size).sum

def payload (t : Directory) := bytes t + 3*entries t

def crossings (t : Directory) (saved : Nat) := (payload t + saved - 1)/saved

variable {w n : Nat}

theorem minimum (xs : Array (BitVec w)) (enough : ∀ y ∈ values xs, y < 2^n) :
    (bandOf xs).stride ≤ n ∧ (bandOf xs).bytes.size ≤ (n*xs.size+7)/8 := by
  have cap := Narrow.minimum.mpr enough
  refine ⟨cap,?_⟩
  rw [bandOf,Narrow.length,values,List.length_map,Array.length_toList]
  unfold values at cap
  have := Nat.mul_le_mul_right xs.size cap
  omega

theorem fetches {xs : Array (BitVec w)} (limit : w ≤ 36) (k : Nat) :
    IndexBits.needed k (bandOf xs).stride ≤ 6 :=
  IndexBits.six (Nat.le_trans (stride xs) limit) _

theorem full_break (t : Directory) (n : Nat) :
    payload t + 5*n ≤ 7*n ↔ crossings t 2 ≤ n := by
  unfold crossings; omega

theorem direct_break (t : Directory) (n : Nat) :
    payload t + 4*n ≤ 7*n ↔ crossings t 3 ≤ n := by
  unfold crossings; omega

end RCompress.PrefixCode.Threshold.Slice.Packed
