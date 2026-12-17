import RCompress.Formats.Container.Profiles.ProfileState

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

structure Scores where
  declared : Bool
  small : Bool
  large : Bool
  lastPad : Bool
  deriving Repr,BEq,DecidableEq

def Scores.read (q : Scores) (p : Profile) :=
  if extended p.convention q.declared then
    q.large && (p.paddingAfterFooter || !q.lastPad)
  else q.small

/-- Directory comparison and the footer check occur only once. -/
def tally (size : Nat) (m : Monitor) : Scores :=
  ⟨m.declared,ProfileOrder.close false m.small,
    ProfileOrder.close true m.large && LayoutState.validEnd m.watch.tail m.debt size,
    m.watch.pad⟩

theorem endEq (m : Monitor) (p : Profile) (size : Nat) :
    LayoutState.validEnd (m.watch.view p) m.debt size =
      (LayoutState.validEnd m.watch.tail m.debt size &&
        (p.paddingAfterFooter || !m.watch.pad)) := by
  by_cases yes : p.paddingAfterFooter
  · simp [Watch.view,yes]
  · simp only [LayoutState.validEnd,Watch.view,yes,physical]
    cases key : m.debt.check m.watch.tail.echo with
    | none => simp [key]
    | some ptr =>
      have h := permits m.watch.tail m.watch.pad size ptr
      simp only [physical] at h
      simp [h,Bool.and_comm,key]

theorem answer (m : Monitor) (p : Profile) (size : Nat) :
    (tally size m).read p = LayoutState.accept size (m.read p) := by
  simp only [Scores.read,tally,Monitor.read]
  by_cases yes : extended p.convention m.declared
  · simp [yes,LayoutState.accept,endEq,Bool.and_assoc]
  · simp [yes,LayoutState.accept]

def scores (f : Frame) := tally f.size (f.entries.foldl Monitor.update (begin f.flags))

theorem layoutAnswer {f : Frame} {xs : Bytes} (ok : f.WireWord xs) (p : Profile) :
    (scores f).read p = true ↔ Layout p f.flags f.entries xs.length := by
  rw [scores,answer,projected,ok.size_eq,LayoutState.agreement _ _ _ (unique_offset ok),layout_iff]

end RCompress.Container.Profiles
