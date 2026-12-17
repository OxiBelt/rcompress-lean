import RCompress.Formats.Container.Profiles.FinalBit
import RCompress.Formats.Container.PacketLayout

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

open ProfileOrder

structure Monitor where
  declared : Bool
  small : Code false
  large : Code true
  watch : Watch
  debt : Debt

def begin (flags : UInt8) : Monitor :=
  ⟨bitTwo flags,initial false,initial true,Watch.start,Debt.start⟩

def Monitor.update (z : Monitor) (a : Located) : Monitor :=
  ⟨z.declared,locateStep false z.small a,locateStep true z.large a,z.watch.push a,
    z.debt.step a⟩

def extended (c : Convention) (b : Bool) :=
  match c with
  | .main => b
  | .ordering => !b

def Monitor.read (z : Monitor) (p : Profile) : LayoutState :=
  if extended p.convention z.declared then
    .extended z.large (z.watch.view p) z.debt
  else .compact z.small

theorem first (flags : UInt8) (p : Profile) :
    (begin flags).read p = LayoutState.start p flags := by
  have eq : extended p.convention (bitTwo flags) = p.convention.footer flags := by
    cases p.convention <;> rfl
  simp only [Monitor.read,begin,LayoutState.start,Watch.initial,eq]

theorem dispatch (z : Monitor) (a : Located) (p : Profile) :
    (z.update a).read p = LayoutState.step p (z.read p) a := by
  rw [Monitor.read,Monitor.update,Monitor.read]
  dsimp only
  split
  · rw [LayoutState.step,Watch.stepEq]
  · rfl

theorem project (z : Monitor) (p : Profile) (xs : List Located) :
    (xs.foldl Monitor.update z).read p = xs.foldl (LayoutState.step p) (z.read p) := by
  induction xs generalizing z with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons,List.foldl_cons,ih,dispatch]

theorem projected (b : UInt8) (p : Profile) (xs : List Located) :
    (xs.foldl Monitor.update (begin b)).read p = LayoutState.result p b xs := by
  rw [project,first,LayoutState.result]

end RCompress.Container.Profiles
