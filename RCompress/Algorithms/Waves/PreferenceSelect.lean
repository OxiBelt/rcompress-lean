import RCompress.Algorithms.Waves.PreferenceRestore

namespace RCompress.LZ.Wave.Preference.Key
variable {α : Type} {g : Preference α} (k : Key g)

/-- Preserve the reverse traversal order of original occurrences. -/
def select (xs : List α) :=
  let entries := xs.zipIdx
  let table := k.tag.bins entries
  (entries.reverse.filter (k.inside table)).map Prod.fst

theorem exact (xs : List α) : k.select xs = g.prune xs := by
  rw [select,k.restore,g.indexed]

theorem certificate (xs : List α) : g.Frontier (· ∈ xs) (k.select xs) := by
  rw [k.exact];exact g.basic xs

theorem change (other : Key g) (xs : List α) : k.select xs = other.select xs := by
  rw [k.exact,other.exact]

theorem bound (xs : List α) : (k.select xs).length ≤ xs.length := by
  rw [k.exact];exact g.length xs

def modulate (n : UInt64) : Key g where
  code x := k.code x % n
  compatible := by
    intro x y h
    rw [k.compatible h]

theorem resize (n : UInt64) (xs : List α) : (k.modulate n).select xs = k.select xs :=
  (k.modulate n).change k xs

def adaptive (cut : Nat) (xs : List α) :=
  if xs.length ≤ cut then g.prune xs else k.select xs

theorem adaptive_eq (cut : Nat) (xs : List α) : k.adaptive cut xs = g.prune xs := by
  unfold adaptive;split
  · rfl
  · exact k.exact xs

end RCompress.LZ.Wave.Preference.Key
