import RCompress.Algorithms.ZstdTable

namespace RCompress.Zstd.BitPath
open LZ Group

theorem ready {xs : Bytes} (small : xs.length ≤ 131072) (k buckets depth : Nat) :
    Live (Estimate.graph k buckets depth xs) := by
  refine ⟨by simpa [Estimate.graph,Graph.indexed],Nat.le_refl _,Graph.order _ _ _ _⟩

/-- The left-to-right block assembler only calls this on bounded
    chunks. For larger stand-alone inputs return a legal literal path. -/
def source (limit k buckets depth : Nat) : Source where
  tokens xs := if xs.length ≤ 131072 then parse (Estimate.graph k buckets depth xs) limit 0
    else xs.map Token.lit
  valid xs := by
    split
    next small =>
      apply Estimate.expand (k := k)
      apply (parse_initial _ [] xs _).mp
      exact Graph.legal_route (parse_valid (ready small k buckets depth) (Nat.zero_le _) limit).1
    next => exact LZ.literals ..

def related (limit k buckets depth : Nat) (other : Source) :=
  ∀ xs : Bytes, xs.length ≤ 131072 →
    (Estimate.graph k buckets depth xs).Route 0 (other.tokens xs) ∧
    Admits limit 0 (other.tokens xs)

def favors (a b : Source) :=
  ∀ xs : Bytes, xs.length ≤ 131072 → score (a.tokens xs) ≤ score (b.tokens xs)

theorem chosen {limit k buckets depth : Nat} {other : Source}
    (present : related limit k buckets depth other) :
    favors (source limit k buckets depth) other := by
  intro xs small
  simp only [source,small,↓reduceIte]
  exact optimal (ready small _ _ _) (Nat.zero_le _) (present xs small).1 (present xs small).2

def full (buckets : Nat) := source 131071 131072 buckets 131071

theorem full_favors (buckets : Nat) (other : Source) : favors (full buckets) other := by
  apply chosen
  intro xs small
  have path : (Estimate.graph 131072 buckets 131071 xs).Route 0 (other.tokens xs) :=
    (Graph.complete_iff (by decide : 3 ≤ (Estimate.restricted 131072).minLength)
      (by decide : (Estimate.restricted 131072).window ≤ 131071)).mpr
      ((parse_initial Group.limits [] xs _).mpr (other.valid xs))
  exact ⟨path,fun q h => (commands (ready small _ _ _) (Nat.zero_le _) path q h).1.1⟩

def oracle : Source :=
  ⟨fun xs => LZ.best Group.limits [] xs score,fun xs => LZ.best_valid Group.limits [] xs score⟩

theorem exact_min (buckets : Nat) {xs : Bytes} (small : xs.length ≤ 131072) :
    score ((full buckets).tokens xs) = score (oracle.tokens xs) :=
  Nat.le_antisymm (full_favors buckets oracle xs small) (best_min score ((full buckets).valid xs))

end RCompress.Zstd.BitPath
