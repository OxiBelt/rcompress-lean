import RCompress.Formats.Brotli.Segmentation.SnapshotFront
import RCompress.Formats.Shared.Words

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

namespace Bank

namespace Gap

def raw : Shared.Words :=
  ⟨2 :: List.replicate 27 0,[97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112]⟩

def words := raw.expand

def runs (a b : Nat) : List Request :=
  List.replicate a (4,0) ++ List.replicate b (4,1)

theorem valid : raw.Valid ∧ words.Valid := by
  have ok : raw.Valid := by
    unfold Shared.Words.Valid
    refine ⟨by decide +kernel,?_,by decide +kernel⟩
    intro x h
    simp [raw] at h
    rcases h with rfl | rfl <;> decide
  exact ⟨ok,Shared.Words.valid ok⟩

theorem recorded : front words (runs 2 4) 4 =
    [(0,⟨0,0,6⟩),(1,⟨1,2,4⟩),(2,⟨2,6,0⟩)] := by decide +kernel

theorem middle : Efficient words (runs 2 4) 1 := by
  have h : (1,Bill.mk 1 2 4) ∈ front words (runs 2 4) 4 := by rw [recorded];simp
  exact ((front_iff ..).mp h).2.2.1

def fee (storage builds : Nat) (i : Nat) :=
  let b := price words i (runs 2 4)
  storage*b.slots+builds*b.work

theorem unsupported {storage builds : Nat} (pos : 0 < storage+builds) :
    fee storage builds 0 < fee storage builds 1 ∨ fee storage builds 2 < fee storage builds 1 := by
  have costs : price words 0 (runs 2 4) = ⟨0,0,6⟩ ∧ price words 1 (runs 2 4) = ⟨1,2,4⟩ ∧
      price words 2 (runs 2 4) = ⟨2,6,0⟩ := by decide +kernel
  simp only [fee,costs.1,costs.2.1,costs.2.2,Bill.work]
  omega

theorem earlyStop :
    (price words 0 (runs 0 4)).work < (price words 1 (runs 0 4)).work ∧
    (price words 2 (runs 0 4)).work < (price words 0 (runs 0 4)).work := by decide +kernel

end Gap

end Bank

end Tile

end RCompress.Brotli.Segment
