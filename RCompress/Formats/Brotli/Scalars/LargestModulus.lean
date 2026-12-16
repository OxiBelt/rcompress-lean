import RCompress.Formats.Brotli.Scalars.ModularComposition

namespace RCompress.Brotli.Scalars

def focus (every : Bool) (ps : List Bytes) := if every then ps else ps.take 1

def widest : List Bytes → Bytes
  | [] => []
  | p::ps =>
    let w := widest ps
    if modulus w ≤ modulus p then p else w

def pivot (every : Bool) (xs : Bytes) := widest (focus every (groups xs))
def period (every : Bool) (xs : Bytes) := modulus (pivot every xs)
def phase (every : Bool) (xs : Bytes) := (image (pivot every xs)).value

theorem upper {p : Bytes} {ps : List Bytes} (hit : p ∈ ps) :
    modulus p ≤ modulus (widest ps) := by
  induction ps with
  | nil => contradiction
  | cons x xs ih =>
    rw [widest]
    rcases List.mem_cons.mp hit with rfl|later
    · split <;> omega
    · have := ih later
      split <;> omega

theorem nested {p q : Bytes} (le : modulus p ≤ modulus q) : modulus p ∣ modulus q := by
  have a := options p
  have b := options q
  generalize modulus p = n at *
  generalize modulus q = m at *
  simp at a b
  rcases a with rfl|rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl|rfl <;>
    first | decide | omega

theorem dividesLargest {p : Bytes} {ps : List Bytes} (hit : p ∈ ps) :
    modulus p ∣ modulus (widest ps) := nested (upper hit)

theorem mapped (every : Bool) (n : Nat) (ps : List Bytes) :
    focus every (act every n ps) = (focus every ps).map (move n) := by
  cases every <;> cases ps <;> rfl

theorem changePivot (ps : List Bytes) (n : Nat) :
    widest (ps.map (move n)) = move n (widest ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,widest,ih,fixed,fixed,widest]
    split <;> rfl

theorem rotates (every : Bool) (n : Nat) (xs : Bytes) :
    pivot every (applyShift every n xs) = move n (pivot every xs) := by
  rw [pivot,repartition,mapped,changePivot];rfl

theorem law (every : Bool) (n : Nat) (xs : Bytes) :
    period every (applyShift every n xs) = period every xs ∧
    phase every (applyShift every n xs) = (phase every xs+n)%period every xs := by
  rw [period,phase,rotates,fixed,moved]
  exact ⟨rfl,rfl⟩

end RCompress.Brotli.Scalars
