import RCompress.Algorithms.Waves.ReverseTokens

namespace RCompress.LZ.Wave.Direct

def left (w cap : Nat) (ts : List Token) := Period.fold w cap (start w) ts

def combine (a : Carry) (z : Back) :=
  a.issued+z.price-(if a.used ≤ z.room then 1 else 0)

variable {w cap : Nat} {p : Limits} {h out u v : Bytes}
    {pre mid post : List Token} {a : Carry} {z : Back}

theorem combine_eq (ok : Back.Good w z) (live : 0 < a.used) :
    combine a z = z.value a := by
  have := ok.2
  rw [combine,Back.value]
  split <;> omega

theorem seam (wide : 0 < w) (first : Expands p h pre u)
    (later : Expands p (h++u) post v) (cap : Nat) :
    Period.cost w cap (pre++post) =
      combine (left w cap pre) (Back.priceOf w cap post) := by
  have ⟨live,le⟩ := Period.more (a := start w) first wide wide (Nat.le_refl _) cap
  have good := Back.holds (Back.initial wide) cap post
  rw [left,Back.priceOf,combine_eq good live,Back.compose (Back.initial wide) live le later,
    Back.value_empty,Period.cost,Period.fold,List.foldl_append]
  rfl

theorem tight (wide : 0 < w) (first : Expands p h pre u)
    (later : Expands p (h++u) post v) (cap : Nat) :
    let joint := Period.cost w cap (pre++post)
    let separate := Period.cost w cap pre + Period.cost w cap post
    joint ≤ separate ∧ separate ≤ joint+1 := by
  dsimp only
  rw [seam wide first later,combine,Back.price_eq wide later]
  change _ ≤ (left w cap pre).issued + Period.cost w cap post ∧
    (left w cap pre).issued + Period.cost w cap post ≤ _
  split <;> omega

theorem probes (wide : 0 < w) (first : Expands p h pre u)
    (localSegment : Expands p (h++u) mid out)
    (later : Expands p ((h++u)++out) post v) (cap : Nat) :
    Period.cost w cap (pre++mid++post) =
      combine (Period.fold w cap (left w cap pre) mid) (Back.priceOf w cap post) := by
  have ⟨l,r⟩ := Period.more (a := start w) first wide wide (Nat.le_refl _) cap
  have ⟨live,room⟩ := Period.more localSegment wide l r cap
  have good := Back.holds (Back.initial wide) cap post
  rw [left,Back.priceOf,combine_eq good live,Back.compose (Back.initial wide) live room later,
    Back.value_empty,Period.cost,Period.fold,List.foldl_append,List.foldl_append]
  rfl

end RCompress.LZ.Wave.Direct
