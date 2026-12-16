import RCompress.Formats.Deflate.Learned.LearnedRunBuckets
import RCompress.Formats.Deflate.Learned.LearnedByteChoices

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint

set_option maxRecDepth 4096 in
theorem endpoints (f : Bool) :
    let tightest := price f 7
    let fastest := price f 0
    Project.Minimal (attainable f) tightest ∧
    Project.Minimal (attainable f) fastest ∧
    WinsAfter tightest fastest ∧ fastest.1-tightest.1 = 7 ∧
    tightest.2-fastest.2 = size f-1 ∧
    Project.Minimal (stored f) (roundPrice fastest) := by
  dsimp only
  rw [frontier,frontier,byte_frontier]
  refine ⟨⟨7,Nat.le_refl _,rfl⟩,⟨0,Nat.zero_le _,rfl⟩,?_,rfl,?_,?_⟩
  · cases f <;> exact ⟨by decide,by decide,rfl,by decide⟩
  · cases f <;> rfl
  · cases f <;> rfl

theorem removed (f : Bool) {j : Nat} (lo : 0 < j) (hi : j ≤ 7) :
    ¬Project.Minimal (stored f) (roundPrice (price f j)) := by
  intro efficient
  have one := congrArg Prod.snd (byte_frontier.mp efficient)
  change max 1 (lead f + 10*j) = 1 at one
  omega

theorem best_bits (f : Bool) {q : Price} (ok : attainable f q) :
    225 ≤ q.1 ∧ (q.1 = 225 → q.2 = size f) := by
  obtain ⟨j,le,eq,low⟩ := complete ok
  refine ⟨by omega,?_⟩
  intro fee
  have limit := (issue_bounds ok).1
  have len : (query f).source.length = size f := List.length_replicate
  rw [len] at limit
  unfold work at low
  unfold size at limit ⊢
  omega

theorem pointwise (f : Bool) (layout : Quote.Layout) (m : Wave.Local.Skip.Mode) (q : Price) :
    let result := Reach.schedule (book f) layout m (query f)
    (q ∈ result.map Solution.price ↔ q ∈ points f) ∧
    (q ∈ (project result).map bytePrice ↔ q = (29,1)) := by
  have wide := (Run.layout f).2.2.2
  have all := (Run.layout f).2.2.1
  constructor
  · rw [Learned.global wide all]
    change Project.Minimal (attainable f) q ↔ _
    rw [frontier]
    simp only [points,List.mem_map,List.mem_range]
    exact exists_congr fun j => and_congr (by omega) Eq.comm
  · rw [compare_bytes wide all,oracle_byte]
    exact byte_frontier

end RCompress.Deflate.Learned.Run
