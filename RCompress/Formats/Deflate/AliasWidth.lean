import RCompress.Cost.AliasOccurrence
import RCompress.Formats.Deflate.HeaderEncode

namespace RCompress.Deflate.Variant
open Wire PrefixCode RCompress.Deflate.Dynamic LZ

def standard (b : Books) (d : Nat) := emit b.ll b.dd (some (.copy d 258))
def alternate (b : Books) (d : Nat) := other b.ll b.dd d

def ordinary (b : Books) := width b.literals 285
def extension (b : Books) := width b.literals 284

theorem last_index : lengthSymbol 258 = 285 ∧ Band.tailBits lengths 258 = [] := by
  decide +kernel

def suffixCost (b : Books) (d : Nat) :=
  (b.dd.word (Band.find d offsets)).length+(Band.tailBits offsets d).length

theorem std_cost (b : Books) (d : Nat) : (standard b d).length = ordinary b + suffixCost b d := by
  have len : (b.ll.word 285).length = ordinary b := high_length ..
  simp only [standard,emit,last_index.1,last_index.2,List.length_append,len,suffixCost,
    List.length_nil]
  omega

theorem alt_cost (b : Books) (d : Nat) :
    (alternate b d).length = extension b + 5 + suffixCost b d := by
  have len : (b.ll.word 284).length = extension b := high_length ..
  simp only [alternate,other,List.length_append,len,low_length,suffixCost];omega

def shared (b : Books) (d : Nat) :=
  1 ≤ d ∧ d ≤ 32768 ∧ b.dd.active (Band.find d offsets)

theorem strict_iff (b : Books) (d : Nat) :
    permitted b.ll b.dd (some (.copy d 258)) ↔ shared b d ∧ 0 < ordinary b := by
  rw [permitted,last_index.1]
  change _ ∧ _ ∧ _ ∧ _ ∧ 0 < ordinary b ∧ _ ↔ _
  unfold shared;grind

theorem extra_iff (b : Books) (d : Nat) :
    canUse b.ll b.dd d ↔ shared b d ∧ 0 < extension b := by
  rw [canUse]
  change _ ∧ _ ∧ 0 < extension b ∧ _ ↔ _
  unfold shared;grind

variable {b : Books} {d : Nat} {bs : Bits}

theorem choices :
    Event b.ll b.dd (some (.copy d 258)) bs ↔ shared b d ∧
      ((0 < ordinary b ∧ bs = standard b d) ∨ (0 < extension b ∧ bs = alternate b d)) := by
  simp only [encoding,Option.some.injEq,Token.copy.injEq,and_true,strict_iff,
    extra_iff,standard,alternate]
  grind

theorem widths {b : Books} (n : Nat) : width b.literals n ≤ 15 := by
  unfold width
  cases hit : b.literals[n]? with
  | none => exact Nat.zero_le _
  | some value => exact b.left.2 value (List.mem_of_getElem? hit)

end RCompress.Deflate.Variant
