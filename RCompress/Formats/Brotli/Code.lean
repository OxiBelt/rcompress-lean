import RCompress.Core.Grammar
import RCompress.Prefix.Counters

namespace RCompress.Brotli
open Wire PrefixCode

/-- A singleton produces its symbol without consuming any input bits.
    All other books require positive length at each active symbol. -/
inductive Code where
  | single (value : Nat)
  | regular (book : Alphabet)

def Code.symbol : Code → Grammar Nat
  | .single s => pure s
  | .regular a => Grammar.code a

def Code.word : Code → Nat → Bits
  | .single _ => fun _ => []
  | .regular a => a.word

def Code.Active : Code → Nat → Prop
  | .single s => fun x => s = x
  | .regular a => a.active

theorem Code.exact {c : Code} {s : Nat} {bs rest : Bits} :
    c.symbol.run bs = some (s,rest) ↔ c.Active s ∧ bs = c.word s ++ rest := by
  cases c with
  | single => simp [Code.symbol,Code.Active,Code.word]
  | regular a => exact a.parse_iff

theorem Code.consume {c : Code} {s : Nat} (ok : c.Active s) (rest : Bits) :
    c.symbol.run (c.word s ++ rest) = some (s,rest) :=
  Code.exact.mpr ⟨ok,rfl⟩

def complete (depth : Nat) (widths : List Nat) : Option Code :=
  if ok : Fits widths depth then
    if used widths depth = 2^depth then some (.regular (fastBook .shorterFirst widths ok))
    else none
  else none

def alphabetBits (n : Nat) := if n ≤ 1 then 0 else (n-1).log2+1

theorem alphabet_fits {s n : Nat} (lt : s < n) : s < 2^alphabetBits n := by
  unfold alphabetBits
  split
  · omega
  · exact Nat.lt_of_le_of_lt (by omega : s ≤ n-1) Nat.lt_log2_self

def simpleLengths (n : Nat) (skew : Bool) : List Nat :=
  match n with
  | 2 => [1,1]
  | 3 => [1,2,2]
  | 4 => if skew then [1,2,3,3] else [2,2,2,2]
  | _ => []

/-- Indexing back by symbol imposes numerical order within each
    equal-length group, even if the transmitted symbols were unsorted. -/
def assignSimple (limit : Nat) (ids : List Nat) (skew : Bool) : List Nat :=
  let lengths := simpleLengths ids.length skew
  (List.range limit).map fun s => lengths[ids.idxOf s]?.getD 0

def simpleBook (limit : Nat) (ids : List Nat) (skew : Bool) : Option Code :=
  if ids.Nodup ∧ ids.all (· < limit) then
    match ids with
    | [x] => some (.single x)
    | _ => complete 3 (assignSimple limit ids skew)
  else none

def simple (limit : Nat) : Grammar Code := do
  let count ← Grammar.field 2
  let ids ← Grammar.fields (alphabetBits limit) (count+1)
  let skew ← if count = 3 then Grammar.bit else pure false
  Grammar.requireSome (simpleBook limit ids skew)

def simpleBits (limit : Nat) (ids : List Nat) (skew : Bool) :=
  low 2 (ids.length-1) ++ putFields (alphabetBits limit) ids ++
  if ids.length = 4 then [skew] else []

theorem simple_read {limit : Nat} {ids : List Nat} {skew : Bool} {c : Code}
    (count : 1 ≤ ids.length ∧ ids.length ≤ 4) (select : ids.length ≠ 4 → skew = false)
    (range : ∀ s ∈ ids, s < limit) (book : simpleBook limit ids skew = some c) (tail : Bits) :
    (simple limit).run (simpleBits limit ids skew ++ tail) = some (c,tail) := by
  have fit : ids.length - 1 < 2^2 := by omega
  have read (rest : Bits) : (Grammar.fields (alphabetBits limit) (ids.length-1+1)).run
      (putFields (alphabetBits limit) ids ++ rest) = some (ids,rest) :=
    readFields_iff.mpr ⟨by omega,fun s hs => alphabet_fits (range s hs),rfl⟩
  by_cases n : ids.length = 4
  · have e : ids.length-1 = 3 := by omega
    have get := read (skew :: tail)
    rw [e] at get
    simp only [simple,simpleBits,List.append_assoc, n,↓reduceIte,List.singleton_append,
      Grammar.run_bind,Grammar.run_field,readLow_emit (by decide : 4-1 < 2^2),
      Option.bind_some,get,Grammar.run_bit]
    simp [Grammar.requireSome,book]
  · have e : ids.length-1 ≠ 3 := by omega
    subst_vars
    simp only [simple,simpleBits,List.append_assoc,n,↓reduceIte,List.nil_append,Grammar.run_bind,
      Grammar.run_field,readLow_emit fit,Option.bind_some,read,e,Grammar.run_pure]
    rw [select n] at book
    simp [Grammar.requireSome,book]

end RCompress.Brotli
