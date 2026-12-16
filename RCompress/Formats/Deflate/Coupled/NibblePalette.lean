import RCompress.Formats.Deflate.Coupled.CachedPortfolio
import RCompress.Formats.Deflate.Coupled.UniversalPairs

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

inductive Tier where
  | dense | single | double | short | far
  deriving Repr, DecidableEq

def tier (a : Window) : Tier :=
  let n := residual a
  if n = 0 then .dense else if n = 1 then .single else if n = 2 then .double
  else if n ≤ 10 then .short else .far

def Tier.fields : Tier → List Nat
  | .dense => [2,0,3,3] ++ List.replicate 7 0 ++ [1]
  | .single => [3,0,3,1] ++ List.replicate 7 0 ++ [2,0]
  | .double => [3,0,3,2] ++ List.replicate 7 0 ++ [1,0]
  | .short => [3,3,3,3] ++ List.replicate 7 0 ++ [1]
  | .far => [2,0,2,2] ++ List.replicate 7 0 ++ [2,0,0]

def Tier.meta (t : Tier) : Metadata := ⟨257,1,t.fields,by cases t <;> decide +kernel⟩

def Tier.bytes : Tier → Nat
  | .dense => 11
  | .far => 13
  | _ => 12

def Tier.charge : Tier → Nat
  | .dense => 35
  | .single | .double => 40
  | .short => 43
  | .far => 45

theorem Tier.valid (t : Tier) : t.meta.valid .complete := by
  cases t <;> unfold Metadata.valid <;> decide +kernel

theorem Tier.total (t : Tier) : 3+(t.meta.bits.length+t.charge) = 8*t.bytes := by
  rw [meta_size]
  cases t <;> rfl

def gap (n : Nat) : List Run :=
  if n ≤ 10 then Pairs.leftOver n
  else if n ≤ 138 then [Catalogue.run n]
  else if n ≤ 148 then Catalogue.run 138 :: Pairs.leftOver (n-138)
  else [Catalogue.run 103,Catalogue.run (n-103)]

def commands (a : Window) : List Run :=
  gap a.val ++ Band.series ++ gap (241-a.val) ++ [⟨4,0⟩,⟨0,0⟩]

def widths (a : Window) :=
  List.replicate a.val 0 ++ List.replicate 15 4 ++ List.replicate (241-a.val) 0 ++ [4]

def fields (a : Window) :=
  (tier a).meta.bits ++ Script.write (tier a).meta (commands a)

theorem span (a : Window) :
    11 ≤ (tier a).bytes ∧ (tier a).bytes ≤ 13 ∧ ((tier a).bytes = 11 ↔ compact a) := by
  simp only [tier,compact]
  repeat' split
  all_goals simp [Tier.bytes] <;> omega

end RCompress.Deflate.Coupled.Nibble
