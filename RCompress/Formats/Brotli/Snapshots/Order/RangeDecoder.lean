import RCompress.Formats.Brotli.Snapshots.Order.RollingScreen

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

open Palette

@[noinline] def install (v : Policy) (vs : List UInt64) : Page.Cache :=
  if vs.length ≤ 32768 then
    match Online.build 16 vs with
    | none => Page.raw vs
    | some s => Page.Ends.fallback vs (output v s.table.toList vs)
  else Page.raw vs

variable (v : Policy)

theorem installed (vs : List UInt64) :
    Ranges.install v vs = Prune.install independent v periods vs := by
  rw [Ranges.install,Prune.install]
  split
  next len =>
    cases h : Online.build 16 vs with
    | none => rfl
    | some s =>
      have rep := (Online.invariant h).1
      have le : s.table.toList.length ≤ 16 := by
        rw [sizeEq rep]
        exact Nat.le_of_not_lt fun e => by
          have fail := (Online.failed 16 vs).mpr e
          rw [h] at fail
          contradiction
      exact congrArg (Page.Ends.fallback vs) (agrees v ⟨rep,le,len⟩)
  next => rfl

def builder (m : Segment.Tile.Layout) : Builder :=
  fun _ ws => Page.freeze (Ranges.install v (labels m ws))

theorem equivalent (m : Segment.Tile.Layout) :
    Ranges.builder v m = Prune.builder independent v periods m := by
  funext n ws
  simp only [Ranges.builder,installed,Prune.builder]

theorem nearest {vs base : List UInt64} (ok : Represents base vs)
    (len : vs.length ≤ 32768) (few : (support vs).length ≤ 16) (u : Nat) :
    (Ranges.install v vs).bytes ≤ (Page.Ends.table u base vs).bytes := by
  rw [installed]
  exact Prune.optimal _ _ _ len few u ok

theorem retained (vs : List UInt64) :
    (Ranges.install v vs).bytes ≤ 8*vs.length := by
  rw [installed]
  exact rawBound ..

theorem atIndex (vs : List UInt64) (i : Nat) : (Ranges.install v vs).get i = vs[i]? := by
  rw [installed]
  exact Prune.lookup ..

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
