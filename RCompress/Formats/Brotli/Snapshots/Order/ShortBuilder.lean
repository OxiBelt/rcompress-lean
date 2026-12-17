import RCompress.Formats.Brotli.Snapshots.Order.AllPeriods
import RCompress.Formats.Brotli.Snapshots.Order.MaterializedOrder

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

open Palette

abbrev Menu := Nat → List Nat

/-- Skip the subset solver for oversize rows and excessive support. -/
@[noinline] def install (v : Policy) (us : Menu) (vs : List UInt64) : Page.Cache :=
  if vs.length ≤ 32768 then
    match Online.build 16 vs with
    | none => Page.raw vs
    | some s =>
      let best := choose v (us vs.length) s.table.toList vs
      Page.Ends.fallback vs best.2
  else Page.raw vs

theorem recover (v : Policy) (us : Menu) (vs : List UInt64) (i : Nat) :
    (install v us vs).get i = vs[i]? := by
  rw [install]
  split
  · cases h : Online.build 16 vs with
    | none => simp [Page.raw]
    | some s =>
      simp only [Page.Ends.fallback]
      split
      · exact (known _ _ (Online.invariant h).1).2.1 _
      · simp [Page.raw]
  · simp [Page.raw]

theorem bounded (v : Policy) (us : Menu) (vs : List UInt64) :
    (install v us vs).bytes ≤ 8*vs.length := by
  rw [install]
  split
  · cases h : Online.build 16 vs with
    | none => simp [Page.raw]
    | some s =>
      simp only [Page.Ends.fallback]
      split
      next h => exact h
      next => simp [Page.raw]
  · simp [Page.raw]

variable {vs other : List UInt64} {u : Nat}

theorem beats (v : Policy) (us : Menu) (len : vs.length ≤ 32768)
    (small : (support vs).length ≤ 16)
    (bound : ∀ base, Represents base vs → base.length ≤ 16 →
      (choose v (us vs.length) base vs).2.bytes ≤ (Page.Ends.table u other vs).bytes) :
    (install v us vs).bytes ≤ (Page.Ends.table u other vs).bytes := by
  have yes : Online.build 16 vs ≠ none := fun h =>
    Nat.not_lt.mpr small ((Online.failed ..).mp h)
  obtain ⟨s,h⟩ := Option.ne_none_iff_exists'.mp yes
  have rep := (Online.invariant h).1
  have low := bound _ rep (by rwa [sizeEq rep])
  simp only [install,ite_eq_left len,h,Page.Ends.fallback]
  split
  · exact low
  · simp only [Page.raw,List.size_toArray];omega

theorem everyUnit (v : Policy) (len : vs.length ≤ 32768)
    (small : (support vs).length ≤ 16) (u : Nat) (valid : Represents other vs) :
    (install v periods vs).bytes ≤ (Page.Ends.table u other vs).bytes :=
  beats v _ len small (fun _ ok fit => every v ok fit len u valid)

theorem everyPower (v : Policy) (len : vs.length ≤ 32768)
    (small : (support vs).length ≤ 16) (u : Nat) (d : Dyadic u) (valid : Represents other vs) :
    (install v (fun _ => powers) vs).bytes ≤ (Page.Ends.table u other vs).bytes :=
  beats v _ len small (fun _ ok fit => dyadic v ok fit len d valid)

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
