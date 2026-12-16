import RCompress.Formats.Deflate.Coupled.UniversalPairs

namespace RCompress.Deflate.Coupled.Pairs
open RCompress.Deflate.Dynamic Wire PrefixCode

def cost (i : Nat) :=
  if slack i = 0 then 92
  else if slack i = 1 then 96
  else if slack i = 2 ∨ excess i ≤ 6 then 98
  else if slack i ≤ 10 then 99 else 100

theorem maxCost (i : Nat) : cost i ≤ 100 := by
  unfold cost
  repeat' first | omega | split

theorem positions (i : Nat) :
    cost i ≤ 96 ↔ slack i ≤ 1 := by
  unfold cost
  repeat' first | omega | split

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem chargedAll : ∀ j : Fin 256, 73+Script.price (metadata (mode j.val)) (program j.val) =
    cost j.val := by decide +kernel

theorem paid (x : UInt8) :
    Carries (model x) x ∧ usedBits (model x) x = 2 ∧
      (model x).bitCount [.lit x] = cost x.toNat := by
  have lit := vector_at (n := 257) (k := x.toNat) x.toNat_lt (by decide)
    (by have := x.toNat_lt;omega)
  have last := vector_at (n := 257) (k := 256) x.toNat_lt (by decide) (by decide)
  have live : width (pairVector x.toNat 257) x.toNat = 1 ∧
      width (pairVector x.toNat 257) 256 = 1 := by
    simp [width,lit,last]
  have body : usedBits (model x) x = 2 := by
    change width (pairVector x.toNat 257) x.toNat + width (pairVector x.toNat 257) 256 = _
    rw [live.1,live.2]
  have size (c : Extra) : (metadata c).bits.length = 68 := by
    rw [meta_size];cases c <;> rfl
  refine ⟨by change 0 < width (pairVector x.toNat 257) x.toNat;omega,body,?_⟩
  rw [charged,body]
  change 3+((metadata (mode x.toNat)).bits ++
    Script.write (metadata (mode x.toNat)) (program x.toNat)).length+2 = _
  rw [List.length_append,size,Script.priced]
  have h : 73+Script.price (metadata (mode x.toNat)) (program x.toNat) =
      cost x.toNat := chargedAll ⟨_,x.toNat_lt⟩
  omega

theorem wire (x : UInt8) :
    Single x (model x) ((model x).raw [.lit x]) (cost x.toNat) ∧
      ((model x).raw [.lit x]).length ≤ 13 := by
  obtain ⟨on,_,price⟩ := paid x
  have h := Coupled.realize on
  rw [price] at h
  exact ⟨h,by have := (unique h).2.2;have := maxCost x.toNat;omega⟩

end RCompress.Deflate.Coupled.Pairs
