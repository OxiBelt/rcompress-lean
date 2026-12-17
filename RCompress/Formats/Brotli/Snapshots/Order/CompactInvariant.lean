import RCompress.Formats.Brotli.Snapshots.Order.ScoresOnly
import RCompress.Formats.Brotli.Snapshots.Order.SubsetBounds

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Codec

variable {α : Type} {fmt : Codec α} {n : Nat} {gain : Reward}

theorem atCellEq (ok : fmt.Exact n gain) {m : Nat} (low : m < 2^n) :
    fmt.atCell n gain m = link (result n gain m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [atCell,next,result,compute]
    apply consistent
    intro i hit
    have lt := (earlier hit).1
    have bound := Nat.lt_trans lt low
    rw [earlierEntry _ _ _ lt,ih _ lt bound,ok _ bound,entry lt]
    rfl

theorem atIndex (ok : fmt.Exact n gain) {m : Nat} (low : m < 2^n) :
    fmt.lookup (fmt.tabulate n gain (2^n)) m = link (result n gain m) := by
  rw [earlierEntry _ _ _ low,atCellEq ok low]
  exact ok m low

theorem equivalent (ok : fmt.Exact n gain) :
    fmt.optimize n gain = solution n gain := by
  let a := fmt.tabulate n gain (2^n)
  let prev := fun j => (fmt.lookup a j).label
  have valid (j : Nat) (lt : j < 2^n) : prev j = (result n gain j).rev.headD 0 :=
    congrArg Link.label (atIndex ok lt)
  have lt : 2^n-1 < 2^n := by have := Nat.two_pow_pos n;omega
  have path := trace valid lt (lengthBound n _)
  have total := atIndex ok lt
  rw [solution,entry lt]
  change Cell.mk (fmt.lookup a (2^n-1)).total (backtrack prev n (2^n-1)) = _
  rw [path]
  unfold a
  rw [total]
  rfl

theorem witness (ok : fmt.Exact n gain) :
    let r := fmt.optimize n gain
    r.rev.reverse.Perm (List.range n) ∧ r.total = objective gain r.rev.reverse ∧
    ∀ order, order.Perm (List.range n) → objective gain order ≤ r.total := by
  rw [equivalent ok]
  exact optimum _ _

end Codec

theorem directEq (n : Nat) (gain : Reward) :
    direct.optimize n gain = solution n gain :=
  Codec.equivalent (fun _ _ => rfl)

end RCompress.Brotli.Snapshots.OrderDP
