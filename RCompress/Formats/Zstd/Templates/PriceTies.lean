import RCompress.Formats.Zstd.Templates.ReusedPair

namespace RCompress.Zstd.Templates
open Wire Huffman

namespace Tie

def xs : Bytes := List.replicate 37 240 ++ [255]
def plan := Plan.mk 240 true
def offer : Group.Offer := ⟨(plan.block false xs).payload,plan.installed noTracks⟩
def localFrame := wrap [selectBlock false xs,selectBlock true xs]
def globalFrame := install 240 xs xs

theorem eligible : Pairs.Valid 240 xs := by
  intro x hit
  simp only [xs,List.mem_append,List.mem_singleton,List.mem_replicate] at hit
  rcases hit with ⟨_,rfl⟩|rfl <;> unfold Pairs.Inside <;> decide

theorem n : xs.length = 38 := by decide
theorem raw (last : Bool) : selectBlock last xs = ⟨last,0,38,xs⟩ := by
  simp only [selectBlock,n]
  rw [ite_eq_right (by decide +kernel)]

theorem tied : offer.payload.length = 38 := by
  have claim : plan.cost 38 = 37 := (by decide +kernel : (Plan.mk 240 true).cost 38 = 37)
  rw [Plan.same,Plan.precise] at claim
  simp only [offer,Plan.block,List.length_append,List.length_singleton,Plan.length,n,claim]

theorem choice (last : Bool) :
    Group.choose noTracks xs last offer = (selectBlock last xs,noTracks) := by
  rw [Group.choose,raw,tied]
  exact ite_eq_right (by change ¬38 < xs.length;rw [n];omega)

theorem sizes : localFrame.length = 88 ∧ globalFrame.length = 74 := by
  have fixed : plainHeader.bytes.length = 6 := by decide +kernel
  constructor
  · simp only [localFrame,wrap,Group.body,List.flatMap_cons,List.flatMap_nil,
      List.length_append,List.length_nil,Block.length,raw,n,fixed]
  · rw [globalFrame,lengthInstall,n];decide +kernel

theorem both (rule : WindowRule) :
    Stream (Group.profile rule) localFrame (xs++xs) ∧
    Stream (Group.profile rule) globalFrame (xs++xs) := by
  have le : xs.length ≤ 131072 := by rw [n];decide
  refine ⟨?_,install_ok eligible eligible le le rule⟩
  have one (last : Bool) (prior : Bytes) :
      Part (Group.ctx rule) noTracks prior (selectBlock last xs) xs noTracks :=
    .raw (select_plain ..) le
  have two := Decoded.cons (one false []) (Decoded.cons (one true ([]++xs)) (.nil ..))
  rw [List.append_nil] at two
  apply frame_valid _ two
  simp only [Group.body,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact .more (Block.shape_iff.mpr ⟨select_valid false le,rfl⟩) (select_last ..)
    (.last (Block.shape_iff.mpr ⟨select_valid true le,rfl⟩) (select_last ..))

end Tie

end RCompress.Zstd.Templates
