import RCompress.Formats.Zstd.Templates.Schedule.HorizonWork

namespace RCompress.Zstd.Templates.Schedule
open Huffman

structure Sample where
  width : Nat
  horizon : Nat
  bytes : Nat
  retained : Nat
  stores : Nat
  edits : Nat
  deriving Repr, DecidableEq, BEq

/-- One logical store per edited slot, plus a full reset per batch. -/
def profile (n h : Nat) (xs : Bytes) : Sample :=
  let chunks := pieces n xs
  let groups := divide h chunks
  let writes := touches (jobs chunks)
  let peaks := groups.map (fun g => g.flatten.length)
  ⟨n,h,6+bill none groups,peaks.foldl max 0,241*groups.length+writes,writes⟩

theorem accounted (n h : Nat) (xs : Bytes) :
    (profile n h xs).bytes = (buffered h n xs).length ∧
    (profile n h xs).edits =
      ((divide h (pieces n xs)).map (fun p => touches (jobs p))).sum := by
  obtain ⟨_,_,ok,ne⟩ := split_spec n xs
  rw [edits,(division h (pieces n xs)).1,buffered,(framed _ ok ne .rfc).2]
  exact ⟨rfl,rfl⟩

theorem peakTest (ns : List Nat) (cap init : Nat) :
    ns.foldl max init ≤ cap ↔ init ≤ cap ∧ ∀ n ∈ ns, n ≤ cap := by
  induction ns generalizing init with
  | nil => simp
  | cons n ns ih =>
    rw [List.foldl_cons,ih,List.forall_mem_cons,← and_assoc]
    exact and_congr (by omega) Iff.rfl

theorem residentCap (n h : Nat) (xs : Bytes) :
    (profile n h xs).retained ≤ max h 1 * Group.width n := by
  apply (peakTest _ _ _).mpr
  refine ⟨Nat.zero_le _,?_⟩
  intro b hit
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp hit
  exact (resident m none).2.1

def Better (a b : Sample) :=
  a.bytes ≤ b.bytes ∧ a.retained ≤ b.retained ∧ a.stores ≤ b.stores ∧
  (a.bytes < b.bytes ∨ a.retained < b.retained ∨ a.stores < b.stores)

instance (a b : Sample) : Decidable (Better a b) := by unfold Better;infer_instance

def pareto (samples : List Sample) :=
  samples.filter (fun s => !(samples.any (fun t => decide (Better t s))))

theorem efficient (samples : List Sample) (s : Sample) :
    s ∈ pareto samples ↔ s ∈ samples ∧ ∀ t ∈ samples, ¬Better t s := by
  simp [pareto]

end RCompress.Zstd.Templates.Schedule
