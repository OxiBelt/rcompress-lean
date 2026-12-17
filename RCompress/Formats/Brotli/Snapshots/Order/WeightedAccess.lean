import RCompress.Formats.Brotli.Snapshots.Order.ShortBound
import RCompress.Formats.Brotli.Snapshots.Order.TransformDeployment

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

open Zeta

structure Bank where
  labels : Nat
  prior : Access
  tailMask : Nat
  prize : Nat

def Bank.fee (a : Bank) (goal : Aim) (i : Nat) :=
  let base := a.prior.query i
  let hit := active a.labels i && contains a.tailMask i
  match goal with
  | .sum => 5*base + if hit then 4 else 0
  | .body => 5*base + if hit then 1 else 0
  | .two =>
    if 4 < a.labels ∧ cardinal a.labels i = 4 ∧ contains a.tailMask i then base+a.prize
    else base

@[noinline] def Bank.assign (a : Bank) (goal : Aim) :=
  (packed.optimize a.labels (a.fee goal)).rev.reverse

namespace Family

@[noinline] def prepare (f : Family) (r : Rates) (hint cap n : Nat) : Bank :=
  let s := summarize n f.earlier
  ⟨n,Access.batch r hint cap s,key f.terminal,f.prize⟩

theorem space (f : Family) (r : Rates) (hint cap n : Nat) :
    (f.prepare r hint cap n).prior.extra ≤ cap := Access.bounded ..

variable {n : Nat} {f : Family}

theorem sameFee (f : Family) (r : Rates) (hint cap n : Nat) (goal : Aim)
    (i : Nat) (lo : i < 2^n) :
    (f.prepare r hint cap n).fee goal i = f.target n goal i := by
  let s := summarize n f.earlier
  have same : (Access.batch r hint cap s).query i = reward n f.earlier i := by
    rw [Access.batch,Access.localEq (Mode.minimum ..).1.1 lo]
    exact congrFun (compiled n f.earlier) i
  unfold s at same
  cases goal with
  | sum =>
    simp only [prepare,Bank.fee,same,target,extreme,sparse]
    by_cases hit : (active n i && contains (key f.terminal) i) = true <;>
      simp only [hit,Bool.false_eq_true,↓reduceIte,Nat.mul_one,Nat.mul_zero]
  | body => simp [prepare,Bank.fee,same,target,extreme,sparse]
  | two =>
    by_cases yes : 4 < n
    · by_cases bit : cardinal n i = 4
      · by_cases ok : contains (key f.terminal) i <;>
          simp [prepare,Bank.fee,same,target,middle,gate,one,atSize,yes,bit,ok]
      · simp [prepare,Bank.fee,same,target,middle,gate,one,atSize,yes,bit]
    · simp [prepare,Bank.fee,same,target,middle,gate,yes]

theorem correct (r : Rates) (hint cap : Nat) (room : f.Room) (small : n ≤ 16) (goal : Aim) :
    (f.prepare r hint cap n).assign goal = solve n (f.target n goal) := by
  have eq := localize packed (sameFee f r hint cap n goal)
  rw [verified room small goal] at eq
  exact congrArg (fun x => x.rev.reverse) eq

end Family

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
