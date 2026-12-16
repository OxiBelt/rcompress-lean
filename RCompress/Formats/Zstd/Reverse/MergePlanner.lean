import RCompress.Formats.Zstd.Reverse.MergeOracle

namespace RCompress.Zstd.Backward.Fuse
open LZ Wave Wave.Joint

structure ReadyQuery (q : Search.Query) : Prop where
  wide : 0 < q.task.width
  small : q.task.source.length ≤ 131072
  diff : q.start.first ≠ q.start.second

structure Planner where
  plans : Search.Query → List (List Token)
  good : ∀ {q ts}, ReadyQuery q → ts ∈ plans q → Good q ts
  exact : ∀ {q p}, ReadyQuery q →
    (p ∈ (plans q).map (fee q) ↔ Project.Minimal (Search.Physical q q.task.work.routes) p)

def exhaustive : Planner where
  plans := oracle
  good _ seen := paths.mp (((Project.order _).basic _).valid _ seen)
  exact := fun h => (enumeration h.wide).trans
    (frontier (r := _) (routes := _) (Work.sound _) (bounded h.small) h.small h.diff).symm

variable {q : Search.Query} {ts : List Token} {x : Search.AnswerRow} {s : Search.Solver}

theorem recovery (ok : ReadyQuery q) (seen : x ∈ s.solve q) :
    Good q x.tokens ∧ fee q x.tokens = Search.view x := by
  have real := (s.answer ok.wide ok.small).valid _ (Search.selected seen)
  have best := (s.restricted ok.wide ok.small).mp (List.mem_map.mpr ⟨x,seen,rfl⟩)
  have ⟨bare,live,_⟩ := Search.unpack real q.task.work.sound
  have body := (Search.delivery real q.task.work.sound ok.small noTracks).2.1
  rw [Search.payload,Search.wire,bare] at body
  have realized := erase live
  rw [bare] at realized
  obtain ⟨inside,_,_,prog,run,len⟩ := real
  have support : Supported q q.task.work.routes x.tokens (Search.view x) :=
    ⟨inside,_,_,realized,body,_,prog,_,run,len⟩
  have neat := excludes q.task.work.sound (bounded ok.small) ok.small ok.diff support best
  have valid : Good q x.tokens := ⟨inside,prog.required_le,neat⟩
  obtain ⟨_,le,_⟩ := lower q.task.work.sound (bounded ok.small) ok.small support
  rw [stable neat] at le
  have issue := (Post.lower ok.wide valid.legal (n := x.price.2) ⟨_,prog,_,run,len⟩).2
  exact ⟨valid,best.2 _ (actual q.task.work.sound ok.small ok.diff (valid.costed ok.wide))
    ⟨le.1,issue⟩⟩

def recoverPlans (s : Search.Solver) : Planner where
  plans r := (s.solve r).map (·.tokens)
  good h mem := by
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
    exact (recovery h hit).1
  exact := by
    intro q p h
    rw [← s.restricted h.wide h.small,List.map_map]
    have eq : (s.solve q).map (fun x => fee q x.tokens) = (s.solve q).map Search.view :=
      List.map_congr_left (fun _ hit => (recovery h hit).2)
    rw [Function.comp_def,eq]

theorem Planner.covers (e : Planner) (h : ReadyQuery q) (p : Price)
    (legal : Search.Physical q q.task.work.routes p) :
    ∃ ts ∈ e.plans q, Under (fee q ts) p := by
  have a := Search.baseline.answer h.wide h.small
  obtain ⟨x,hit,le⟩ := Project.covers Search.view (Search.covers q.task.work.sound h.small a) legal
  have best := (Search.baseline.restricted h.wide h.small).mp (List.mem_map.mpr ⟨_,hit,rfl⟩)
  obtain ⟨ts,seen,eq⟩ := List.mem_map.mp ((e.exact h).mpr best)
  exact ⟨ts,seen,eq.symm ▸ le⟩

end RCompress.Zstd.Backward.Fuse
