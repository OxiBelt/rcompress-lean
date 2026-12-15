import RCompress.Formats.Container.SemanticGaps
import RCompress.Formats.Container.PeakCounterexample

namespace RCompress.Container.Transport
open Placement RCompress.Container.Stream

def plan (ps : List Piece) := Trade.efficient (safe ps)

def Short (p : Profile) (ps : List Piece) (c : Trade.Cost) :=
  ∃ i, i ≤ ps.length ∧ allowed ps i ∧ Joint.observe p (Batch.gap ps i) = some c

/-- Independent family over physical spellings. Require the original
    explicit targets as well as actual successful packet execution. -/
def Real (p : Policy) (spec : Brotli.Standard) (k : Nat) (ps : List Piece) (c : Trade.Cost) :=
  ∃ i, i ≤ ps.length ∧ ∃ a : Joint.Spelling,
    let g := Batch.gap ps i
    a.Legal g p.profile ∧ Fixed g a.index.size ∧
    (Extraction.decode p spec k full [a.bytes g p.profile]).isSome ∧
    a.measure .stream g p.profile = c

def Optimal (p : Policy) (spec : Brotli.Standard) (k : Nat) (ps : List Piece) (c : Trade.Cost) :=
  Real p spec k ps c ∧ ∀ x, Real p spec k ps x → ¬Trade.Beats x c

variable {ps : List Piece} {c : Trade.Cost}

theorem short (p : Profile) (good : Trade.Source ps) :
    Short p ps c ↔ ∃ a ∈ safe ps, a.cost = c := by
  rw [filtering]
  constructor
  · rintro ⟨i,le,yes,hit⟩
    rw [← Joint.same (good.every i)] at hit
    obtain ⟨b,src,eq⟩ := Option.map_eq_some_iff.mp hit
    have which := Joint.query le src
    refine ⟨Joint.reprice ps b,List.mem_filter.mpr
      ⟨(Joint.present p good).mpr ⟨b,⟨i,le,src⟩,rfl⟩,(perGap ..).mpr ?_⟩,?_⟩
    · change allowed ps b.query
      rwa [which]
    · rw [Joint.reprice,which];exact eq
  · rintro ⟨a,h,rfl⟩
    obtain ⟨mem,yes⟩ := List.mem_filter.mp h
    obtain ⟨b,⟨i,le,source⟩,rfl⟩ := (Joint.present p good).mp mem
    have which := Joint.query le source
    refine ⟨i,le,?_,?_⟩
    · rw [← which];exact (perGap ..).mp yes
    · rw [← Joint.same (good.every i),source,Option.map_some,Joint.reprice,which]

end RCompress.Container.Transport

namespace RCompress.Container.Transport
open Placement RCompress.Container.Stream

variable {ps : List Piece} {p : Policy} {spec : Brotli.Standard} {k : Nat}
    {out : Archive × Nat} {c : Trade.Cost} (good : Trade.Source ps)
    (success : payload p spec k ps = some out)

include good success

theorem sound (ok : Short p.profile ps c) : Real p spec k ps c := by
  obtain ⟨i,le,can,hit⟩ := ok
  let s := Batch.gap ps i
  by_cases pass : s.allowed
  · cases pick : s.pick with
    | none =>
      change Joint.observe p.profile s = some c at hit
      simp [Joint.observe,pass,pick] at hit
    | some d =>
      rw [Joint.emitted pass pick] at hit
      have legal := Joint.Spelling.standard (good.every i) pass pick p.profile
      have ⟨fixed,yes⟩ := transfer false success legal
        (parts := [(Joint.Spelling.canonical s d).bytes s p.profile]) (by simp [s]) can
      rw [Packed.equivalent] at yes
      exact ⟨i,le,_,legal,fixed,by rw [yes];rfl,Option.some.inj hit⟩
  · change Joint.observe p.profile s = some c at hit
    simp [Joint.observe,guard,pass] at hit;contradiction

theorem reduce (ok : Real p spec k ps c) :
    ∃ b, Short p.profile ps b ∧ Trade.Covers b c := by
  obtain ⟨i,le,a,legal,fixed,yes,rfl⟩ := ok
  have can := (iff_exec false success legal (parts := [a.bytes (Batch.gap ps i) p.profile])
    (by simp)).mpr ⟨fixed,by rw [Packed.equivalent];exact yes⟩
  obtain ⟨d,pick,_,cover⟩ := Joint.Spelling.dominate (good.every i) legal
  have permitted := (Joint.Spelling.linked (good.every i) legal).2.2
  exact ⟨_,⟨i,le,can,Joint.emitted permitted pick p.profile⟩,(cover .stream).1⟩

theorem optimal {a : Trade.Site} :
    a ∈ plan ps ↔ a ∈ safe ps ∧ Optimal p spec k ps a.cost := by
  rw [plan,Trade.fast (layout ps),Trade.Sweep.all_iff,Trade.Sweep.Efficient]
  constructor
  · rintro ⟨mem,undominated⟩
    refine ⟨mem,sound good success ((short p.profile good).mpr ⟨_,mem,rfl⟩),?_⟩
    intro c possible better
    obtain ⟨b,ok,le⟩ := reduce good success possible
    obtain ⟨x,inside,rfl⟩ := (short p.profile good).mp ok
    apply undominated x inside
    unfold Trade.Covers at le
    unfold Trade.Beats at *
    omega
  · rintro ⟨mem,_,all⟩
    exact ⟨mem,fun b inside => all _ (sound good success
      ((short p.profile good).mpr ⟨_,inside,rfl⟩))⟩

theorem frontier : c ∈ (plan ps).map Trade.Site.cost ↔ Optimal p spec k ps c := by
  rw [List.mem_map]
  constructor
  · rintro ⟨a,h,rfl⟩
    exact ((optimal good success).mp h).2
  · intro yes
    obtain ⟨b,observed,le⟩ := reduce good success yes.1
    have same : c = b := by
      have no := yes.2 b (sound good success observed)
      refine Joint.Spelling.antisymm ?_ le
      unfold Trade.Covers at *
      unfold Trade.Beats at no
      omega
    subst b
    obtain ⟨a,h,rfl⟩ := (short p.profile good).mp observed
    exact ⟨a,(optimal good success).mpr ⟨h,yes⟩,rfl⟩

end RCompress.Container.Transport

namespace RCompress.Container.Transport
open Placement RCompress.Container.Stream

theorem chosen {ps : List Piece} {a : Trade.Site} {p : Policy} {spec : Brotli.Standard}
    {k : Nat} {out : Archive × Nat} {parts : List Bytes} (good : Trade.Source ps)
    (success : payload p spec k ps = some out) (mem : a ∈ plan ps)
    (bytes : parts.flatten = Trade.render ps p.profile a) (guarded : Bool) :
    Packed.decode guarded p spec k full parts =
      some (publish (shift (Batch.gap ps a.query).pos a.span) out) ∧
    ((Packed.decode guarded p spec k full parts).map (fun t => t.1.visible)) = some out.1.visible ∧
    Optimal p spec k ps a.cost := by
  obtain ⟨live,optimalCost⟩ := (optimal good success).mp mem
  rw [filtering,List.mem_filter] at live
  have allowed := (perGap ..).mp live.2
  obtain ⟨b,h,e⟩ := (Joint.present p.profile good).mp live.1
  subst a
  let g := Batch.gap ps b.query
  let d := Placement.shifted g.template b.span
  obtain ⟨_,pick,emit,_,_,width⟩ := Trade.selected good h
  have valid : g.allowed := by
    change g.emit p.profile = _ at emit
    rw [Split.emit] at emit
    split at emit
    · assumption
    · contradiction
  have legal := Joint.Spelling.standard (good.every b.query) valid pick p.profile
  have spelling : parts.flatten = (Joint.Spelling.canonical g d).bytes g p.profile := by
    rw [Joint.Spelling.emitted];exact bytes
  have run := (transfer guarded success legal spelling allowed).2
  have count : (Joint.Spelling.canonical g d).index.size = b.span :=
    (Chunk.make_size (.directory d)).trans width.symm
  change Packed.decode guarded p spec k full parts =
    some (publish (shift g.pos (Joint.Spelling.canonical g d).index.size) out) at run
  rw [count] at run
  exact ⟨run,by rw [run];exact congrArg some (visible _ _),optimalCost⟩

end RCompress.Container.Transport
