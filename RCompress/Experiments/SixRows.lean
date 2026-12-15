import RCompress.Cost.FixedLong

namespace RCompress.Deflate.Describe.Number.Test
open RCompress.Deflate.Dynamic (Metadata)

def allSix : Metadata := ⟨257,1,[3,5,0,6,1,2,4,6],by decide +kernel⟩

theorem fields : allSix.valid .complete ∧ shortWins (prices allSix) 0 := by
  unfold Metadata.valid shortWins
  decide +kernel

theorem six_survive :
    let xs := proposals (prices allSix) 0 false 34 0
    xs.length = 6 ∧ xs.Nodup := by
  dsimp only
  decide +kernel

def only (n : Nat) (c : Counts) :=
  let p := prices allSix
  let xs := proposals p 0 false n 0
  xs.contains c && xs.all (fun y => y == c || bill p 0 c < bill p 0 y)

theorem all_needed :
    only 1 ⟨1,0,0,0⟩ = true ∧
    ∀ j ∈ List.range 5, only (10+6*j) ⟨0,j,1,0⟩ = true := by
  decide +kernel

end RCompress.Deflate.Describe.Number.Test
