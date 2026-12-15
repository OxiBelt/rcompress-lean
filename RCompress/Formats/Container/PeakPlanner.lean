import RCompress.Formats.Container.PeakColumns
import RCompress.Formats.Container.PeakCounterexample
import RCompress.Formats.Container.PlacementPlanner
import RCompress.Formats.Container.PlacementCascade

namespace RCompress.Container.Placement.Joint
open Trade

def plan (ps : List Piece) := Trade.efficient (live ps)

def Candidate (p : Profile) (ps : List Piece) (a : Site) :=
  ∃ b, Trade.Materialized p ps b ∧ a = reprice ps b

def Observed (p : Profile) (ps : List Piece) (c : Cost) :=
  ∃ i, i ≤ ps.length ∧ observe p (Batch.gap ps i) = some c

def Optimal (p : Profile) (ps : List Piece) (a : Site) :=
  Candidate p ps a ∧ ∀ c, Observed p ps c → ¬Beats c a.cost

variable {ps : List Piece} {p : Profile} {a : Site} {c : Cost}

theorem present (p : Profile) (good : Trade.Source ps) :
    a ∈ live ps ↔ Candidate p ps a := by
  rw [all,oracle,List.mem_map,Candidate]
  simp only [Trade.present p good,Trade.Materialized,eq_comm (a := a)]

theorem query {i : Nat} (le : i ≤ ps.length) {b : Site}
    (got : Trade.observe p (Batch.gap ps i) = some b) : b.query = i := by
  rw [Trade.observe] at got
  split at got
  · contradiction
  · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp got
    cases eq
    exact Batch.back le

theorem atCost (p : Profile) (good : Trade.Source ps) :
    Observed p ps c ↔ ∃ a ∈ live ps, a.cost = c := by
  constructor
  · rintro ⟨i,le,hit⟩
    rw [← same (good.every i)] at hit
    obtain ⟨b,source,eq⟩ := Option.map_eq_some_iff.mp hit
    refine ⟨reprice ps b,(present p good).mpr ⟨b,⟨i,le,source⟩,rfl⟩,?_⟩
    rw [reprice,query le source]
    exact eq
  · rintro ⟨a,mem,rfl⟩
    obtain ⟨b,⟨i,le,source⟩,rfl⟩ := (present p good).mp mem
    exact ⟨i,le,by rw [← same (good.every i),source,Option.map_some,reprice,query le source]⟩

theorem eligible (p : Profile) (good : Trade.Source ps) :
    a ∈ plan ps ↔ Optimal p ps a := by
  rw [plan,Trade.fast (shape ps),Sweep.all_iff,Sweep.Efficient,Optimal,present p good]
  refine and_congr_right' ?_
  constructor
  · intro h c observed
    obtain ⟨b,mem,rfl⟩ := (atCost p good).mp observed
    exact h b mem
  · intro h b mem
    exact h _ ((atCost p good).mpr ⟨_,mem,rfl⟩)

end RCompress.Container.Placement.Joint

namespace RCompress.Container.Placement.Joint
open Trade RCompress.Container.Stream.Pressure

variable {ps : List Piece} {p : Profile} {a : Site}

theorem selected (good : Trade.Source ps) (ok : Candidate p ps a) :
    let u := Batch.gap ps a.query
    let d := Placement.shifted u.template a.span
    a.query ≤ ps.length ∧ u.pick = some d ∧ u.emit p = some (render ps p a) ∧
    inspect p (render ps p a) = some (u.file p d) ∧
    (render ps p a).length = a.cost.bytes ∧
    a.cost.available = u.pos+a.span ∧ a.cost.queue = frameBill .stream p (u.file p d) ∧
    (∀ wire, Spans u.template wire → a.span ≤ wire.length) := by
  obtain ⟨b,source,rfl⟩ := ok
  obtain ⟨bound,picked,emit,check,cost,span⟩ := Trade.selected good source
  let u := Batch.gap ps b.query
  let d := Placement.shifted u.template b.span
  refine ⟨bound,picked,emit,check,congrArg Cost.bytes cost,?_,?_,?_⟩
  · change b.cost.available = u.pos+b.span
    rw [← cost,Trade.measured,Trade.ready,← span]
  · exact (price_eq p (good.every b.query) picked).symm
  · intro wire valid
    change b.span ≤ _
    rw [span]
    exact (Streams.shortest u.ordered
      (Option.map_eq_some_iff.mpr ⟨_,picked,rfl⟩ :
        Streams.write u.template = some (Chunk.put (.directory d)))).2.2 _ valid

end RCompress.Container.Placement.Joint

namespace RCompress.Container.Placement.Joint
open Trade RCompress.Container.Stream RCompress.Container.Stream.Pressure

theorem packetCost {ps : List Piece} {a : Site} {p : Policy} {s : Brotli.Standard}
    {k cap : Nat} {parts : List Bytes} {out : Archive × Nat} (good : Trade.Source ps)
    (ok : a ∈ plan ps) (wire : parts.flatten = render ps p.profile a)
    (done : Extraction.decode p s k cap parts = some out) (m : Nat) :
    Wire.Occupancy.Within (Packed.driver false p s k cap) packet (.header Frame.signature)
      parts.flatten m ↔ a.cost.queue ≤ m := by
  obtain ⟨input,_⟩ := (eligible p.profile good).mp ok
  obtain ⟨_,_,_,parsed,_,_,cost,_⟩ := selected good input
  rw [cost]
  exact budget done (by rw [wire];exact Frame.parse_iff.mpr (inspect_iff.mp parsed).1) m

theorem charges (ps : List Piece) :
    let w := Sweep.traffic (low (live ps)) (high (live ps))
    Batch.comparisons ps ≤ 33*(Builder.dir ps).entries.length+ps.length+34 ∧
    scanVisits ps = 2*ps.length ∧ w.heads ≤ 2*ps.length ∧
    w.pulled ≤ ps.length+1 ∧ w.keys ≤ 5*(ps.length+1) := by
  have len : (live ps).length ≤ ps.length+1 :=
    Nat.le_trans (List.length_filterMap_le id (candidates ps)) (Nat.le_of_eq (slots ps))
  have h := Trade.work (shape ps)
  exact ⟨Batch.linear ps,(Joint.work ps).2.1,by dsimp only at h ⊢;omega⟩

end RCompress.Container.Placement.Joint
