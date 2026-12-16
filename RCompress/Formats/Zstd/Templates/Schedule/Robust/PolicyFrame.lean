import RCompress.Formats.Zstd.Templates.Schedule.Robust.ExactExpansion

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def wire (b : Nat) (ps : Batches) := wrap (stream b none ps).emitted

theorem wireCost (b : Nat) (ps : Batches) :
    (wire b ps).length = 6+(stream b none ps).cost := by
  rw [wire,wrap,List.length_append,amount,show plainHeader.bytes.length = 6 by decide +kernel]

theorem grammar (b : Nat) {ps : Batches} (ready : Ready ps) (fits : Fits ps.flatten)
    (live : ps.flatten ≠ []) (rule : WindowRule) :
    Stream (Group.profile rule) (wire b ps) ps.flatten.flatten := by
  obtain ⟨ms,path,eq,_⟩ := schedule b none ready
  obtain ⟨_,sem,_⟩ := realizes path fits rule []
  rw [wire,eq]
  exact frame_valid (shape live fits _ _ _) sem

def batches (h w : Nat) (xs : Bytes) := divide h (pieces w xs)
def encode (b h w : Nat) (xs : Bytes) := wire b (batches h w xs)

theorem roundtrip (b h w : Nat) (xs : Bytes) (rule : WindowRule)
    {k : Nat} (enough : xs.length ≤ k) :
    readSeriesFast (Group.profile rule) k (encode b h w xs) = some xs := by
  obtain ⟨eq,_,fits,live⟩ := split_spec w xs
  obtain ⟨joined,ready,_⟩ := division h (pieces w xs)
  have sem := grammar b ready (joined.symm ▸ fits) (joined.symm ▸ live) rule
  rw [joined,eq] at sem
  exact (Templates.exact ..).mpr ⟨sem,enough⟩

theorem comparison (b h w : Nat) (xs : Bytes) :
    let ps := batches h w xs
    let extra := (stream b none ps).risk
    let original := (Schedule.encode w xs).length
    let size := (encode b h w xs).length
    original ≤ size ∧ size ≤ original+extra ∧ extra ≤ 14*(ps.length-1) ∧
    size ≤ 6+baseline (jobs (pieces w xs))+min (expansion (ps.length-1))
      ((ps.length-1)*min b 6) := by
  let ps := batches h w xs
  obtain ⟨_,_,fits,_⟩ := split_spec w xs
  have eq : ps.flatten = pieces w xs := (division h (pieces w xs)).1
  have ready : Ready ps := (division h (pieces w xs)).2.1
  have lo := (bound b none ready).1
  have hi := accumulated b none ps
  have upper := sharpUpper b ps
  have limit := guarded b none ps
  rw [eq] at lo hi upper limit
  dsimp only
  rw [encode,wireCost,Schedule.encode,forecast fits]
  change value none (jobs (pieces w xs)) ≤ _ at lo
  unfold predicted value at *
  unfold ps at *
  omega

theorem worst (cuts : Nat) :
    (wire 6 (Cycle.source cuts)).length =
      6+baseline (jobs (Cycle.source cuts).flatten)+expansion cuts ∧
    ∀ rule, Stream (Group.profile rule) (wire 6 (Cycle.source cuts))
      (Cycle.source cuts).flatten.flatten := by
  rw [wireCost,Cycle.equality,Nat.add_assoc]
  refine ⟨rfl,grammar 6 (Cycle.ready cuts).1 (Cycle.ready cuts).2 ?_⟩
  unfold Cycle.source
  split
  · decide
  · simp [Cycle.buyHigh]

end Robust

end RCompress.Zstd.Templates.Schedule
