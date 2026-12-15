import RCompress.Formats.Container.SpellingDominance
import RCompress.Formats.Container.PeakCounterexample
import RCompress.Experiments.Container

namespace RCompress.Container.Placement.Joint
open Trade RCompress.Container.Stream.Pressure

/-- Expanded structural objective. Neither gap nor field spellings are
    chosen by the planner. Keep the encoded source chunks fixed. -/
def Alternative (p : Profile) (ps : List Piece) (c : Cost) :=
  ∃ i, i ≤ ps.length ∧ ∃ a : Spelling, a.Legal (Batch.gap ps i) p ∧
    a.measure .stream (Batch.gap ps i) p = c

def Best (p : Profile) (ps : List Piece) (c : Cost) :=
  Alternative p ps c ∧ ∀ b, Alternative p ps b → ¬Beats b c

variable {s : Split} {p : Profile} {d : Directory} {ps : List Piece} {a : Site} {c : Cost}

theorem emitted (can : s.allowed) (pick : s.pick = some d) (p : Profile) :
    observe p s = some ((Spelling.canonical s d).measure .stream s p) := by
  simp only [observe,guard,can,↓reduceIte,Bind.bind,Option.bind,Option.pure_def,pick,
    Spelling.measure,Spelling.emitted,Spelling.file,Spelling.ready]
  rw [Frame.put,Frame.put,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.append_assoc,List.cons_append]
  rfl

theorem larger (good : Trade.Source ps) (ok : Observed p ps c) : Alternative p ps c := by
  obtain ⟨i,le,hit⟩ := ok
  by_cases valid : (Batch.gap ps i).allowed
  · cases eq : (Batch.gap ps i).pick with
    | none => simp [observe,valid,eq] at hit
    | some d =>
      rw [emitted valid eq] at hit
      exact ⟨i,le,_,Spelling.standard (good.every i) valid eq p,Option.some.inj hit⟩
  · simp [observe,guard,valid] at hit
    contradiction

theorem smaller (good : Trade.Source ps) (ok : Alternative p ps c) :
    ∃ d, Observed p ps d ∧ Covers d c := by
  obtain ⟨i,le,alt,h,rfl⟩ := ok
  obtain ⟨d,pick,_,cover⟩ := Spelling.dominate (good.every i) h
  exact ⟨_,⟨i,le,emitted (Spelling.linked (good.every i) h).2.2 pick p⟩,(cover .stream).1⟩

end RCompress.Container.Placement.Joint

namespace RCompress.Container.Placement.Joint
open Trade

variable {ps : List Piece} {a : Site} {p : Profile} {c : Cost}

theorem challenge (good : Trade.Source ps) :
    (∀ b, Observed p ps b → ¬Beats b c) ↔ (∀ b, Alternative p ps b → ¬Beats b c) := by
  constructor
  · intro h b possible better
    obtain ⟨d,real,le⟩ := smaller good possible
    apply h d real
    unfold Covers at le
    unfold Beats at *
    omega
  · exact fun h b appears => h b (larger good appears)

theorem plan_iff (p : Profile) (good : Trade.Source ps) :
    a ∈ plan ps ↔ Candidate p ps a ∧ Best p ps a.cost := by
  rw [eligible p good,Optimal,challenge good,Best]
  exact ⟨fun h => ⟨h.1,larger good ((atCost p good).mpr
    ⟨a,(present p good).mpr h.1,rfl⟩),h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem frontier (p : Profile) (good : Trade.Source ps) :
    c ∈ (plan ps).map Site.cost ↔ Best p ps c := by
  rw [List.mem_map]
  constructor
  · rintro ⟨x,mem,rfl⟩
    exact ((plan_iff p good).mp mem).2
  · intro ok
    obtain ⟨d,h,bound⟩ := smaller good ok.1
    have no := ok.2 d (larger good h)
    have eq : c = d := by
      refine Spelling.antisymm ?_ bound
      unfold Beats at no
      unfold Covers at *
      omega
    subst d
    obtain ⟨x,mem,rfl⟩ := (atCost p good).mp h
    exact ⟨x,(plan_iff p good).mpr ⟨(present p good).mp mem,ok⟩,rfl⟩

end RCompress.Container.Placement.Joint

namespace RCompress.Container.Placement.Joint
open Trade

theorem covers {p : Profile} {ps : List Piece} {c : Cost} (good : Trade.Source ps)
    (ok : Alternative p ps c) : ∃ a ∈ plan ps, Covers a.cost c := by
  obtain ⟨d,source,low⟩ := smaller good ok
  obtain ⟨a,mem,rfl⟩ := (atCost p good).mp source
  let pool := (live ps).filter fun x => decide (Covers x.cost c)
  let rank := fun x : Site => x.cost.bytes+x.cost.queue+x.cost.available
  have hit : a ∈ pool := List.mem_filter.mpr ⟨mem,decide_eq_true low⟩
  let best := pool.minOn rank (List.ne_nil_of_mem hit)
  have first : best ∈ pool := List.minOn_mem
  obtain ⟨inSet,test⟩ := List.mem_filter.mp first
  have fits := of_decide_eq_true test
  refine ⟨best,?_,fits⟩
  rw [plan,Trade.fast (shape ps),Sweep.all_iff]
  refine ⟨inSet,?_⟩
  intro b candidate better
  have bounds : Covers b.cost c := by
    unfold Covers at *
    unfold Beats at better
    omega
  have within : b ∈ pool := List.mem_filter.mpr ⟨candidate,decide_eq_true bounds⟩
  have minimum : rank best ≤ rank b := List.apply_minOn_le_of_mem within
  unfold rank at minimum
  unfold Beats at better
  omega

end RCompress.Container.Placement.Joint
