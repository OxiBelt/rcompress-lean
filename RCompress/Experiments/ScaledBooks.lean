import RCompress.Cost.OneSlotGap

namespace RCompress.Deflate.Surplus
open PrefixCode PrefixCode.Dual RCompress.Deflate.Dynamic

def lengthsOf (merged : Bool) :=
  (List.range 13).map (·+1) ++ [if merged then 14 else 15] ++
  List.replicate 242 0 ++ [15] ++ List.replicate 27 0 ++
  (if merged then [15] else [15,15])

def books (merged : Bool) : Books :=
  ⟨lengthsOf merged,[1],by cases merged <;> decide +kernel,by decide⟩

theorem valid (merged : Bool) :
    CountsOK (books merged) ∧ Legal .complete (books merged).literals (books merged).distances ∧
      Required (books merged).literals (support merged) := by
  unfold CountsOK Legal Required
  cases merged <;> decide +kernel

theorem header (merged : Bool) :
    ∃ h, HeaderSpec .complete (books merged) h := by
  obtain ⟨_,_,ok⟩ := write_exists (valid merged).1 (valid merged).2.1
  exact ⟨_,ok⟩

theorem achieves (merged : Bool) (k : Nat) :
    weight (freq k merged) (width (books merged).literals) (support merged) = minimum k merged := by
  have price :
      weight scales (width (books merged).literals) (support merged) =
        (if merged then 65519 else 65521) ∧
      weight (units merged) (width (books merged).literals) (support merged) = 30 := by
    cases merged <;> decide +kernel
  rw [linear,price.1,price.2,minimum,anchor]
  cases merged <;> simp <;> omega

end RCompress.Deflate.Surplus
