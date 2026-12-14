import RCompress.Formats.Brotli.Distance
import RCompress.Formats.Brotli.Bounds
import RCompress.Formats.Brotli.FastPrefix

namespace RCompress.Brotli
open Wire

/-- Small positive integers through 256, used for type and tree counts. -/
def small : Grammar Nat := do
  if ← Grammar.bit then
    let w ← Grammar.field 3
    let x ← Grammar.field w
    return 1 + 2^w + x
  else return 1

def putSmallCount (n : Nat) :=
  if n = 1 then [false] else
    let w := (n-1).log2
    true :: (low 3 w ++ low w (n-1-2^w))

theorem small_emit {n : Nat} (lo : 1 ≤ n) (hi : n ≤ 256) (tail : Bits) :
    small.run (putSmallCount n ++ tail) = some (n,tail) := by
  rw [putSmallCount]
  split
  next e => subst n; rfl
  next other =>
    have nz : n-1 ≠ 0 := by omega
    have fits : (n-1).log2 < 2^3 := (Nat.log2_lt nz).mpr (by omega)
    have low := Nat.log2_self_le nz
    have top := Nat.lt_log2_self (n := n-1)
    rw [Nat.pow_succ] at top
    have e : n-1-2^(n-1).log2 < 2^(n-1).log2 := by omega
    simp [small,readLow_emit fits,readLow_emit e]
    omega

theorem small_bounds {xs tail : Bits} {n : Nat} (e : small.run xs = some (n,tail)) :
    1 ≤ n ∧ n ≤ 256 := by
  simp only [small,Grammar.run_bind] at e
  obtain ⟨⟨x,r⟩,_,more⟩ := Option.bind_eq_some_iff.mp e
  cases x with
  | false => cases more; decide
  | true =>
    simp only [↓reduceIte,Grammar.run_bind,Grammar.run_field] at more
    obtain ⟨⟨w,b⟩,h,next⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨z,r⟩,hz,done⟩ := Option.bind_eq_some_iff.mp next
    cases done
    have len := (readLow_iff.mp h).1
    have fit : z < 2^w := (readLow_iff.mp hz).1
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 7 by omega)
    change 1 ≤ 1+2^w+z ∧ 1+2^w+z ≤ 256
    omega

structure Switches where
  types : Code
  counts : Code

structure Category where
  size : Nat := 1
  codes : Option Switches := none
  previous : Nat := 1
  current : Nat := 0
  remaining : Nat := 0
  seen : List Nat := [0]

def blockCount (code : Code) : Grammar Nat := do
  let tag ← code.symbol
  band blockCounts blocks_ok tag

def category : Grammar Category := do
  let n ← small
  if n = 1 then pure {}
  else
    let types ← prefixCode (n+2)
    let counts ← prefixCode 26
    let count ← blockCount counts
    return {size := n,codes := some ⟨types,counts⟩,remaining := count}

def nextType (s : Category) (sym : Nat) : Nat :=
  if sym = 0 then s.previous
  else if sym = 1 then (s.current+1)%s.size
  else sym-2

def Category.change (s : Category) (kind count : Nat) :=
  { s with
    current := kind, previous := s.current, remaining := count-1,
    seen := if kind ∈ s.seen then s.seen else kind :: s.seen }

/-- Return the updated category. Its current type applies to this symbol.
    Only the category actually consumed is advanced. RFC 7932 §2
    requires adjacent blocks in that category to have different types. -/
def Category.request (s : Category) : Grammar Category := do
  match s.codes with
  | none => pure s
  | some codes =>
    if s.remaining ≠ 0 then return {s with remaining := s.remaining-1}
    let tag ← codes.types.symbol
    let count ← blockCount codes.counts
    let k := nextType s tag
    if k < s.size ∧ 0 < count ∧ k ≠ s.current then pure (s.change k count) else Grammar.reject

def Category.covered (s : Category) :=
  (List.range s.size).all (fun i => s.seen.contains i)

theorem next_bound (s : Category) (pos : 1 < s.size) (prev : s.previous < s.size)
    {tag : Nat} (limit : tag < s.size+2) : nextType s tag < s.size := by
  simp only [nextType]
  split
  · exact prev
  split
  · exact Nat.mod_lt _ (by omega)
  · omega

theorem switch_count (s : Category) (k n : Nat) (pos : 0 < n) :
    (s.change k n).remaining+1 = n ∧ (s.change k n).previous = s.current ∧
    (s.change k n).current = k := by
  exact ⟨Nat.sub_add_cancel pos,rfl,rfl⟩

end RCompress.Brotli
