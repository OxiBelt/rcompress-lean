import RCompress.Cost.ZstdExact

namespace RCompress.Zstd.BitPath
open Group LZ

def longest : List Sequence → Nat
  | [] => 0
  | q::qs => max q.literals (longest qs)

theorem longest_iff (qs : List Sequence) (k : Nat) :
    longest qs ≤ k ↔ ∀ q ∈ qs, q.literals ≤ k := by
  induction qs with
  | nil => simp [longest]
  | cons q qs ih => simp [longest,Nat.max_le,ih]

/-- The least literal horizon admitting a specific comparison parse.
    The final literal residue is never truncated. -/
def horizon (ts : List Token) := longest (groups 0 ts)

theorem least (ts : List Token) (k : Nat) : horizon ts ≤ k ↔ Admits k 0 ts :=
  longest_iff _ _

def adaptive (base : Source) (k buckets depth : Nat) : Source where
  tokens xs := (source (horizon (base.tokens xs)) k buckets depth).tokens xs
  valid xs := (source (horizon (base.tokens xs)) k buckets depth).valid xs

theorem preserves (base : Source) (k buckets depth : Nat)
    (ready : ∀ xs : Bytes, xs.length ≤ 131072 →
      (Estimate.graph k buckets depth xs).Route 0 (base.tokens xs)) :
    favors (adaptive base k buckets depth) base := by
  intro xs small
  have path := ready xs small
  simp only [adaptive,source,small,↓reduceIte]
  exact optimal (BitPath.ready small _ _ _) (Nat.zero_le _) path ((least ..).mp (Nat.le_refl _))

def guided (k buckets depth : Nat) :=
  adaptive (Estimate.source k buckets depth) k buckets depth

theorem prices (k buckets depth : Nat) :
    favors (guided k buckets depth) (Estimate.source k buckets depth) :=
  preserves _ _ _ _ (fun xs _ => Bellman.parse_valid (Estimate.solver k buckets depth xs) 0)

theorem guided_size (k buckets depth requested : Nat) (xs : Bytes) (opt : Bool) :
    (frame (engine (guided k buckets depth) opt) requested xs).length ≤
      (frame (engine (Estimate.source k buckets depth) false) requested xs).length +
        (turns xs (width requested)+1)*overhead (width requested) :=
  wire_bound (prices k buckets depth) opt requested xs

end RCompress.Zstd.BitPath
