import RCompress.Formats.Brotli.Snapshots.Order.MaskSearch

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

open Palette

def output (g : Gather) (v : Policy) (base vs : List UInt64) :=
  let final := search g v base.length (ranks base vs)
  emit base vs final.best

@[noinline] def install (g : Gather) (v : Policy) (vs : List UInt64) : Page.Cache :=
  if vs.length ≤ 32768 then
    match Online.build 16 vs with
    | none => Page.raw vs
    | some s => Page.Ends.fallback vs (Scored.output g v s.table.toList vs)
  else Page.raw vs

variable (g : Gather) (v : Policy) {base vs : List UInt64}

theorem sameOutput (ok : Eligible base vs) :
    output g v base vs = Ranges.output v base vs := by
  rw [output,complete g v (scope ok),Ranges.agrees v ok,make,propose]
  simp [ranks]

theorem installed (vs : List UInt64) : Scored.install g v vs = Ranges.install v vs := by
  rw [Scored.install,Ranges.install]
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
      exact congrArg (Page.Ends.fallback vs) (sameOutput g v ⟨rep,le,len⟩)
  next => rfl

theorem optimalBytes (ok : Represents base vs) (len : vs.length ≤ 32768)
    (few : (support vs).length ≤ 16) (u : Nat) :
    (Scored.install g v vs).bytes ≤ (Page.Ends.table u base vs).bytes := by
  rw [installed]
  exact nearest v ok len few u

theorem lookup (vs : List UInt64) (i : Nat) : (Scored.install g v vs).get i = vs[i]? := by
  rw [installed]
  exact Ranges.atIndex ..

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
