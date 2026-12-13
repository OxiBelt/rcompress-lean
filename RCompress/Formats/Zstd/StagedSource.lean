import RCompress.Algorithms.ZstdStagedTable
import RCompress.Algorithms.LiteralHorizon

namespace RCompress.Zstd.BitPath.Stage
open LZ Group

def source (limit k buckets depth : Nat) : Source where
  tokens xs := if xs.length ≤ 131072 then result (Estimate.graph k buckets depth xs) limit
    else xs.map Token.lit
  valid xs := by
    split
    next small =>
      apply Estimate.expand (k := k)
      apply (parse_initial _ [] xs _).mp
      exact Graph.legal_route (solved (ready small k buckets depth) limit).1
    next => exact LZ.literals ..

def guided (k buckets depth : Nat) : Source where
  tokens xs :=
    let limit := horizon ((Estimate.source k buckets depth).tokens xs)
    (source limit k buckets depth).tokens xs
  valid xs := (source _ k buckets depth).valid xs

theorem same (limit k buckets depth : Nat) (xs : Bytes) :
    score ((source limit k buckets depth).tokens xs) =
      score ((BitPath.source limit k buckets depth).tokens xs) := by
  by_cases fit : xs.length ≤ 131072
  · simpa [source,BitPath.source,fit] using equal_score (ready fit k buckets depth) limit
  · simp [source,BitPath.source,fit]

theorem guided_eq (k buckets depth : Nat) (xs : Bytes) :
    score ((guided k buckets depth).tokens xs) =
      score ((BitPath.guided k buckets depth).tokens xs) :=
  same (horizon ((Estimate.source k buckets depth).tokens xs)) k buckets depth xs

theorem bound (k buckets depth requested : Nat) (opt : Bool) (xs : Bytes) :
    (frame (engine (guided k buckets depth) opt) requested xs).length ≤
      (frame (engine (Estimate.source k buckets depth) false) requested xs).length +
        (turns xs (width requested)+1)*overhead (width requested) := by
  apply wire_bound
  intro chunk small
  rw [guided_eq]
  exact prices k buckets depth chunk small

theorem optimum (buckets : Nat) (other : Source) :
    favors (source 131071 131072 buckets 131071) other := by
  intro xs small
  rw [same]
  exact full_favors buckets other _ small

end RCompress.Zstd.BitPath.Stage
