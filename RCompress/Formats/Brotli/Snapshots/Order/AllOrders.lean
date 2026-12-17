import RCompress.Formats.Brotli.Snapshots.Order.PeriodTotals

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

open Palette

@[noinline] def install (h : Filter) (v : Policy) (us : Menu) (vs : List UInt64) : Page.Cache :=
  if vs.length ≤ 32768 then
    match Online.build 16 vs with
    | none => Page.raw vs
    | some s => Page.Ends.fallback vs (make h v (us vs.length) s.table.toList vs)
  else Page.raw vs

variable (h : Filter) (v : Policy) (us : Menu) (vs : List UInt64)

theorem sameCache : install h v us vs = Tail.install v us vs := by
  rw [install,Tail.install]
  split
  next len =>
    cases t : Online.build 16 vs with
    | none => rfl
    | some s =>
      have rep := (Online.invariant t).1
      have sz : s.table.toList.length ≤ 16 := by
        rw [sizeEq rep]
        exact Nat.le_of_not_lt (fun e => by
          have eq := (Online.failed 16 vs).mpr e
          rw [t] at eq;contradiction)
      have ok : Eligible s.table.toList vs := ⟨rep,sz,len⟩
      simp only [Page.Ends.fallback,coincide h v (us vs.length) ok]
      split
      · apply congrArg (Page.Cache.mk _)
        funext i
        exact (retrieve h v _ ok i).trans ((known _ _ rep).2.1 i).symm
      · rfl
  next => rfl

theorem lookup (i : Nat) : (install h v us vs).get i = vs[i]? := by
  rw [sameCache];exact Tail.recover ..

theorem rawBound : (install h v us vs).bytes ≤ 8*vs.length := by
  rw [sameCache];exact Tail.bounded ..

theorem optimal (len : vs.length ≤ 32768) (few : (support vs).length ≤ 16)
    (u : Nat) {base : List UInt64} (ok : Represents base vs) :
    (install h v periods vs).bytes ≤ (Page.Ends.table u base vs).bytes := by
  rw [sameCache];exact everyUnit _ len few u ok

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
