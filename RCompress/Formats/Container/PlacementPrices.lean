import RCompress.Formats.Container.PlacementCursor

namespace RCompress.Container.Placement.Trade
open Builder

structure Basis where
  bytes : Nat
  baseOK : Bool
  ordered : Bool
  deriving Repr, BEq

def basis (ps : List Piece) : Basis :=
  ⟨ptr ps,Placement.valid (dir ps),foundation ps⟩

structure Site where
  query : Nat
  pos : Nat
  span : Nat
  left : Nat
  right : Nat
  cost : Cost
  deriving Repr, BEq, DecidableEq, Inhabited

def approved (b : Basis) (v : View) (x : Nat) :=
  b.baseOK && b.ordered && v.1.pos < 2^63 && localGap v.1.last v.2.first &&
    limits v.2.largest x

def evaluate (b : Basis) (v : View) (i x : Nat) : Option Site :=
  if approved b v x then
    some ⟨i,v.1.pos,x,v.1.seen,v.2.future,
      price b.bytes v.1.pos v.1.seen v.2.future x⟩
  else none

/-- Reference materialization using the independent single-cut
    choice, the generated wire image and a full queue replay. -/
def observe (p : Profile) (s : Split) : Option Site := do
  if !s.allowed then none else
    let d ← s.pick
    return ⟨s.back.length,s.pos,(Chunk.put (.directory d)).length,
      mass s.left,mass s.right,measured s p d⟩

theorem local_iff (s : Split) :
    localGap (describe s).1.last (describe s).2.first ↔
      Gap (s.left.filterMap event) (s.right.filterMap event) := by
  rw [Gap,previous_event,localGap,decide_eq_true_eq]
  rfl

theorem approved_iff (p : Profile) (s : Split) :
    approved (basis (s.front++s.back)) (describe s) (solve s.template) ↔
    (s.emit p).isSome := by
  rw [approved,progress,emit_ok,passes,valid]
  simp only [Bool.and_eq_true,decide_eq_true_eq,local_iff,basis]
  have high : (describe s).2.largest = latest s.template.later := rfl
  rw [high]
  grind

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade
open Builder

theorem observed (p : Profile) (s : Split) :
    (observe p s).isSome = (s.emit p).isSome := by
  unfold observe Split.emit
  cases s.allowed <;> cases s.pick <;> rfl

theorem complete (p : Profile) (s : Split) (plain : s.Plain) (x : Nat)
    (actual : Placement.valid (dir (s.front++s.back)) → x = solve s.template) :
    evaluate (basis (s.front++s.back)) (describe s) s.back.length x = observe p s := by
  by_cases base : Placement.valid (dir (s.front++s.back))
  · rw [actual base,evaluate]
    split
    next yes =>
      have h := (emit_ok p s).mp ((approved_iff p s).mp yes)
      obtain ⟨d,hit⟩ := Option.isSome_iff_exists.mp ((admissible s).mpr h.2)
      have info : choose s.template = some d := by
        rw [Split.pick,Streams.choices s.ordered] at hit;exact hit
      have len : (Chunk.put (.directory d)).length = solve s.template :=
        (Placement.optimal (Option.map_eq_some_iff.mpr ⟨_,info,rfl⟩ :
          write s.template = some (Chunk.put (.directory d)))).2.1
      rw [progress]
      simp only [observe,h.1,Bool.not_true,Bool.false_eq_true,↓reduceIte,hit,
        Option.bind_eq_bind,Option.bind_some,Option.pure_def,exact p plain h.1 hit,len]
      rfl
    next no =>
      have e : (observe p s).isSome = false :=
        Bool.eq_false_iff.mpr (by rw [observed];exact fun h => no ((approved_iff p s).mpr h))
      exact (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp e)).symm
  · have e : (observe p s).isSome = false := by
      rw [observed, Bool.eq_false_iff, Ne, emit_ok]
      exact fun h => base (Bool.and_eq_true_iff.mp h.2).1
    rw [Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp e)]
    simp [evaluate,approved,basis,base]

theorem query (p : Profile) {ps : List Piece} {i x : Nat} (validIndex : i ≤ ps.length)
    (ok : (Batch.gap ps i).Plain) (read : (Batch.spans ps)[i]? = some x) :
    evaluate (basis ps) (describe (Batch.gap ps i)) i x = observe p (Batch.gap ps i) := by
  have correct : Placement.valid (dir ps) → x = solve (Batch.gap ps i).template := by
    intro good
    exact Option.some.inj (read.symm.trans (Batch.lookup (valid_iff.mp good).1 validIndex))
  have full := complete p (Batch.gap ps i) ok x (by rw [Batch.joined];exact correct)
  rw [Batch.joined,Batch.back validIndex] at full
  exact full

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade
open Builder

theorem delivers {s : Split} {p : Profile} {a : Site} (ok : s.Plain)
    (hit : observe p s = some a) :
    ∃ d, s.emit p = some (s.bytes p d) ∧ inspect p (s.bytes p d) = some (s.file p d) ∧
      a.cost = measured s p d ∧ a.query = s.back.length := by
  unfold observe at hit
  split at hit
  next => contradiction
  next good =>
    have yes : s.allowed := by simpa using good
    obtain ⟨d,sel,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact ⟨d,by simp [Split.emit,yes,sel],
      inspect_iff.mpr (Split.structured ok yes sel p),rfl,rfl⟩

theorem profiles (s : Split) (plain : s.Plain) (p r : Profile) :
    observe p s = observe r s := by
  rw [← complete p s plain (solve s.template) (fun _ => rfl),
    ← complete r s plain (solve s.template) (fun _ => rfl)]

end RCompress.Container.Placement.Trade
