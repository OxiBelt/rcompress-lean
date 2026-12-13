import RCompress.Cost.LaneCost
import RCompress.Cost.StreamBudget

namespace RCompress.Zstd.Literals.Lane
open Wire Huffman

def twoWeights : Bytes := directWeights [1]
def six : Bytes := List.replicate 6 0

theorem two : BookSpec binary twoWeights := by
  refine ⟨[1],direct_spec (by decide) (by decide) (by simp),finish_iff.mp ?_⟩
  rfl

theorem ready (n : Nat) : Supported binary.alphabet (List.replicate n 0) := by
  intro b h
  rw [List.eq_of_mem_replicate h]
  exact Nat.zero_lt_succ _

theorem shortestReuse : (packStreams binary true six).length = 10 ∧
    Section (some binary) six (some binary) (reuse binary true six) :=
  ⟨by decide +kernel,reuse_spec (by decide) (ready 6) (by decide) (by decide +kernel)⟩

theorem shortestFresh : (twoWeights ++ packStreams binary true six).length = 12 ∧
    Section none six (some binary) (fresh binary twoWeights true six) :=
  ⟨by decide +kernel,fresh_spec none two (ready 6) (by decide) (by decide +kernel)⟩

theorem firstImpossible {n m k f : Nat} {bs : Bits} (coded : 2 ≤ k) (kind : k < 4)
    (lo : 1 ≤ f) (format : f < 4) (plain : n < 2^extent f) (packed : m < 2^extent f)
    (short : n < 6 ∨ m < 6) :
    bitsHeader (low 2 k ++ low 2 f ++ low (extent f) n ++ low (extent f) m ++ bs) = none := by
  have ff : f < 2^2 := format
  have kk : k < 2^2 := kind
  have no : ¬ (f = 0 ∨ (6 ≤ n ∧ 6 ≤ m)) := by omega
  simp only [bitsHeader,List.append_assoc,readLow_emit kk,readLow_emit ff,
    Option.bind_eq_bind,Option.bind_some,Nat.not_lt.mpr coded,↓reduceIte,
    readLow_emit plain,readLow_emit packed,no]

theorem missingBytes {n m k : Nat} {four : Bool} (small : m < minimum ⟨k,n,m,four⟩)
    (v : Option Book) (cap : Nat) (input payload : Bytes)
    (hit : readHeader input = some (⟨k,n,m,four⟩,payload)) : read v cap input = none := by
  cases outcome : read v cap input with
  | none => rfl
  | some p =>
    rw [read] at outcome
    simp only [Option.bind_eq_bind,hit,Option.bind_some] at outcome
    split at outcome
    next =>
      obtain ⟨⟨part,_⟩,cut,more⟩ := Option.bind_eq_some_iff.mp outcome
      obtain ⟨_,got,_⟩ := Option.bind_eq_some_iff.mp more
      have bound := dataCost (data_exact.mp got)
      rw [(cut_iff.mp cut).1] at bound
      exact False.elim (Nat.not_lt_of_ge bound small)
    next => contradiction

end RCompress.Zstd.Literals.Lane
