import RCompress.Core.BitCapture
import RCompress.Formats.Brotli.BookFields

namespace RCompress.Brotli.Bridge
open Wire

inductive Recipe where
  | short (ids : List Nat) (skew : Bool)
  | long (mode : Nat) (payload : Bits)
  deriving Repr, DecidableEq

def Recipe.emit (n : Nat) : Recipe → Bits
  | .short ids skew => low 2 1 ++ simpleBits n ids skew
  | .long mode raw => low 2 mode ++ raw

def Recipe.slots : Recipe → Nat
  | .short ids _ => ids.length
  | .long .. => 0

/-- Parse the intersection directly. Simple fields have the original
    bit width. Both kinds of book compile at the smaller support cap. -/
def describe (n m : Nat) : Grammar (Code × Recipe) := do
  let k ← Grammar.field 2
  if k = 1 then
    let (ids,skew) ← fields n
    let c ← Grammar.requireSome (simpleBook (min n m) ids skew)
    return (c,.short ids skew)
  else
    let (c,raw) ← (complex (min n m) k).verbatim
    return (c,.long k raw)

variable {n m k : Nat} {bs rest : Bits} {c : Code} {plan : Recipe}

theorem common_complex :
    (complex (min n m) k).run bs = some (c,rest) ↔
    (complex n k).run bs = some (c,rest) ∧ c.Limited m := by
  rw [Bounded.reduced (Nat.min_le_left n m)]
  refine and_congr_right fun read => ?_
  have all : c.Limited n := (Bounded.reduced (Nat.le_refl n)).mp read |>.2
  simp only [Code.Limited,Nat.lt_min]
  exact ⟨fun h i live => (h i live).2,fun h i live => ⟨all i live,h i live⟩⟩

theorem intersection :
    (∃ plan, (describe n m).run bs = some ((c,plan),rest)) ↔
    (prefixCode n).run bs = some (c,rest) ∧ c.Limited m := by
  rw [prefixCode,Grammar.run_bind]
  simp only [describe,Grammar.run_bind,Grammar.run_field]
  cases readLow 2 bs with
  | none => simp
  | some head =>
    obtain ⟨j,tail⟩ := head
    simp only [Option.bind_some]
    split
    · rw [simple_iff]
      simp only [Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists,require_iff,
        Grammar.run_pure,Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨_,ids,skew,_,read,_,_,⟨ok,rfl⟩,⟨rfl,rfl⟩,rfl⟩
        obtain ⟨first,cap⟩ := (common (recover read).1).mp ok
        exact ⟨⟨_,_,read,first⟩,cap⟩
      · rintro ⟨⟨ids,skew,read,ok⟩,limit⟩
        exact ⟨_,_,_,_,read,_,_,⟨(common (recover read).1).mpr ⟨ok,limit⟩,rfl⟩,⟨rfl,rfl⟩,rfl⟩
    · rw [← common_complex,Grammar.run_iff]
      simp only [Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists,Grammar.verbatim_iff,
        Grammar.run_pure,Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨_,_,_,_,read,⟨rfl,rfl⟩,rfl⟩
        exact ⟨_,read⟩
      · rintro ⟨_,read⟩
        exact ⟨_,_,_,_,read,⟨rfl,rfl⟩,rfl⟩

/-- Involutive even for an unsorted field list or a nonminimal complex
    spelling. The target may be followed by any continuation. -/
theorem exchange (hit : (describe n m).run bs = some ((c,plan),rest)) :
    bs = plan.emit n ++ rest ∧ plan.slots ≤ 4 ∧
      ∀ tail, (describe m n).run (plan.emit m ++ tail) = some ((c,plan),tail) := by
  rw [describe,Grammar.run_bind,Grammar.run_field] at hit
  obtain ⟨⟨j,ys⟩,first,last⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨fit,rfl⟩ := readLow_iff.mp first
  dsimp only at last
  split at last
  next simple =>
    subst j
    simp only [Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists,require_iff,
      Grammar.run_pure,Option.some.injEq,Prod.mk.injEq] at last
    obtain ⟨ids,skew,_,read,_,_,⟨built,rfl⟩,⟨rfl,rfl⟩,rfl⟩ := last
    obtain ⟨few,choice,rfl⟩ := recover read
    have valid := simple_bound built
    have target : simpleBook m ids skew = _ := (simple_transport few built).mpr
      (fun i h => (Nat.lt_min.mp (valid i h)).2)
    refine ⟨(List.append_assoc ..).symm,few.2,?_⟩
    intro tail
    simp only [Recipe.emit,List.append_assoc,describe,Grammar.run_bind,Grammar.run_field,
      readLow_emit (by decide : 1 < 2^2),Option.bind_some,↓reduceIte,
      fields_read few choice target,Nat.min_comm m n,built,Grammar.requireSome,Grammar.run_pure]
  next other =>
    simp only [Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists,Grammar.verbatim_iff,
      Grammar.run_pure,Option.some.injEq,Prod.mk.injEq] at last
    obtain ⟨_,raw,_,⟨good,rfl⟩,⟨rfl,rfl⟩,rfl⟩ := last
    refine ⟨(List.append_assoc ..).symm,Nat.zero_le _,?_⟩
    intro tail
    have rawRead := Grammar.verbatim_iff.mpr (And.intro good (rfl : raw ++ tail = _))
    simp only [Recipe.emit,List.append_assoc,describe,Grammar.run_bind,Grammar.run_field,
      readLow_emit fit,Option.bind_some,other,↓reduceIte,Nat.min_comm m n,rawRead,Grammar.run_pure]

theorem emit_cost (plan : Recipe) (n m : Nat) :
    (plan.emit n).length + plan.slots * alphabetBits m =
      (plan.emit m).length + plan.slots * alphabetBits n := by
  cases plan <;> simp only [Recipe.emit,Recipe.slots,simpleBits,List.length_append,
    low_length,putFields_len,Nat.zero_mul] <;> omega

end RCompress.Brotli.Bridge
