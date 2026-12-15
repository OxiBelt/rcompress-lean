import RCompress.Formats.Container.PlacementWings
import RCompress.Formats.Container.PlacementCascade

namespace RCompress.Container.Placement.Trade

def plan (ps : List Piece) := efficient (live ps)

def Materialized (p : Profile) (ps : List Piece) (a : Site) :=
  ∃ i, i ≤ ps.length ∧ observe p (Batch.gap ps i) = some a

def Optimal (p : Profile) (ps : List Piece) (a : Site) :=
  Materialized p ps a ∧ ∀ b, Materialized p ps b → ¬Beats b.cost a.cost

theorem choices {ps : List Piece} (good : Source ps) (p : Profile) (a : Site) :
    a ∈ plan ps ↔ Optimal p ps a := by
  rw [plan,fast (live_layout ps),Sweep.all_iff,Sweep.Efficient,Optimal]
  exact and_congr (present p good) (forall_congr' fun _ =>
    imp_congr_left (present p good))

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade

/-- Use only with a retained plan record for the same immutable source.
    Do not accept positions or spans supplied by an untrusted caller. -/
def render (ps : List Piece) (p : Profile) (a : Site) : Bytes :=
  let s := Batch.gap ps a.query
  s.bytes p (shifted s.template a.span)

theorem selected {ps : List Piece} {p : Profile} {a : Site}
    (ok : Source ps) (hit : Materialized p ps a) :
    let s := Batch.gap ps a.query
    let d := shifted s.template a.span
    a.query ≤ ps.length ∧ s.pick = some d ∧
      s.emit p = some (render ps p a) ∧
      inspect p (render ps p a) = some (s.file p d) ∧
      measured s p d = a.cost ∧ a.span = (Chunk.put (.directory d)).length := by
  obtain ⟨i,bound,eq⟩ := hit
  unfold observe at eq
  split at eq
  next => contradiction
  next yes =>
    obtain ⟨d,h,raw⟩ := Option.bind_eq_some_iff.mp eq
    cases raw
    have good : (Batch.gap ps i).allowed := by simpa using yes
    have fixed := (Split.picked h).2
    dsimp only [render]
    rw [Batch.back bound,← fixed]
    exact ⟨bound,h,by simp [Split.emit,good,h],
      inspect_iff.mpr (Split.structured (ok.every _) good h p),rfl,rfl⟩

theorem certified {ps : List Piece} {a : Site} (ok : Source ps)
    (hit : a ∈ plan ps) (p : Profile) :
    let s := Batch.gap ps a.query
    let d := shifted s.template a.span
    inspect p (render ps p a) = some (s.file p d) ∧
      (render ps p a).length = a.cost.bytes ∧
      (∀ candidate, Spans s.template candidate → a.span ≤ candidate.length) ∧
      (∀ b, Materialized p ps b → ¬ Beats b.cost a.cost) := by
  obtain ⟨valid,optimal⟩ := (choices ok p a).mp hit
  obtain ⟨_,pick,_,file,price,span⟩ := selected ok valid
  refine ⟨file,?_,?_,optimal⟩
  · exact congrArg Cost.bytes price
  · intro candidate spelling
    rw [span]
    exact (Streams.shortest (Batch.gap ps a.query).ordered
      (Option.map_eq_some_iff.mpr ⟨_,pick,rfl⟩ : Streams.write (Batch.gap ps a.query).template =
        some (Chunk.put (.directory (shifted (Batch.gap ps a.query).template a.span))))).2.2 _ spelling

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade

def Covers (u v : Cost) :=
  u.bytes ≤ v.bytes ∧ u.queue ≤ v.queue ∧ u.available ≤ v.available

instance (u v : Cost) : Decidable (Covers u v) := by unfold Covers;infer_instance

theorem represents {ps : List Piece} {z : Site} (mem : z ∈ live ps) :
    ∃ x ∈ plan ps, Covers x.cost z.cost := by
  let sub := (live ps).filter fun a => decide (Covers a.cost z.cost)
  let rank := fun a : Site => a.cost.bytes+a.cost.queue+a.cost.available
  have included : z ∈ sub := List.mem_filter.mpr ⟨mem,by simp [Covers]⟩
  have ne : sub ≠ [] := List.ne_nil_of_mem included
  let best := sub.minOn rank ne
  have existsBest : best ∈ sub := List.minOn_mem
  obtain ⟨inList,lower⟩ := List.mem_filter.mp existsBest
  have weak := of_decide_eq_true lower
  refine ⟨best,?_,weak⟩
  rw [plan,fast (live_layout ps),Sweep.all_iff]
  refine ⟨inList,?_⟩
  intro b h better
  have below : Covers b.cost z.cost := by
    unfold Covers at *
    unfold Beats at better
    omega
  have inSub : b ∈ sub := List.mem_filter.mpr ⟨h,decide_eq_true below⟩
  have minimum : rank best ≤ rank b := List.apply_minOn_le_of_mem inSub
  unfold Beats at better
  unfold rank at minimum
  omega

theorem charges (ps : List Piece) :
    let w := Sweep.traffic (low (live ps)) (high (live ps))
    Batch.comparisons ps ≤ 33*(Builder.dir ps).entries.length+ps.length+34 ∧
      w.heads ≤ 2*ps.length ∧ w.pulled ≤ ps.length+1 ∧ w.keys ≤ 5*(ps.length+1) := by
  have bound : (live ps).length ≤ ps.length+1 :=
    Nat.le_trans (List.length_filterMap_le id (candidates ps)) (Nat.le_of_eq (slots ps))
  have w := work (live_layout ps)
  exact ⟨Batch.linear ps,by dsimp only at w ⊢;omega⟩

end RCompress.Container.Placement.Trade
