import RCompress.Algorithms.PriceEndpoints

namespace RCompress.Deflate.Describe.Number.Cache
open Joint
open RCompress.Deflate.Dynamic (Metadata)

def grid (r s d n : Nat) :=
  let pair := record r s d n
  (List.range 8).map pair.read

theorem all (r s d n : Nat) :
    grid r s d n = (List.range 8).map (ask r s d n) := by
  apply List.map_congr_left
  intro l mem
  exact replay _ _ _ _ (by have := List.mem_range.mp mem;omega)

theorem queries (r s d n : Nat) : (grid r s d n).length = 8 := by simp [grid]

def witnessA : Metadata :=
  ⟨257,1,[0,0,7,0,1,2,3,4,5,6,7],by decide +kernel⟩
def witnessB : Metadata :=
  ⟨257,1,[1,0,7,0,2,3,4,5,6,7],by decide +kernel⟩
def witnessC : Metadata :=
  ⟨257,1,[0,0,7,5,1,2,3,4,6,7],by decide +kernel⟩
def witnessD : Metadata :=
  ⟨257,1,[0,0,7,6,1,2,3,4,5,7],by decide +kernel⟩

theorem trees :
    witnessA.valid .complete ∧ witnessB.valid .complete ∧
      witnessC.valid .complete ∧ witnessD.valid .complete := by
  unfold Metadata.valid;decide +kernel

def atEnd (m : Metadata) := ask (prices m 16) (prices m 17) (prices m 0) 141

theorem both_observations :
    atEnd witnessA 0 = none ∧ atEnd witnessB 0 = none ∧
    atEnd witnessA 7 = some 28 ∧ atEnd witnessB 7 = some 17 ∧
    atEnd witnessC 7 = some 28 ∧ atEnd witnessD 7 = some 28 ∧
    atEnd witnessC 0 = some 705 ∧ atEnd witnessD 0 = some 846 := by
  decide +kernel

end RCompress.Deflate.Describe.Number.Cache
