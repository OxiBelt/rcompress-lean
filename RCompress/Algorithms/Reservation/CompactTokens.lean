import RCompress.Algorithms.Reservation.CompactCeiling
import RCompress.Algorithms.Reservation.GrowthInflate

namespace RCompress.LZ.Reservation.Compact
namespace Deflate
open RCompress.Deflate RCompress.Deflate.Dynamic Scheduled

def packet (p : Limits) (a : Buffer.History) (credit : Nat) (ts : List Token) :
    Except Fault (Bytes × Buffer.History × Nat) :=
  match Buffer.process p (Buffer.stage a) credit ts with
  | .error e => .error e
  | .ok (out,left) => .ok (out.out.toList,Compact.release a.control out,left)

theorem packetEq : packet = Buffer.Batch.decode := by
  funext p a k ts
  unfold packet
  rw [releaseEq]
  rfl

theorem threshold {a b : Buffer.History} {plan : List Nat} {prior out : Bytes}
    {w k left width : Nat} {part ts : List Token}
    (ok : Buffer.Holds a (min 32768 w) plan prior)
    (mem : part ∈ group width ts)
    (hit : packet (Fused.policy w) a k part = .ok (out,b,left)) :
    let cap := min 32768 w
    let gain := Compact.saved a.control.bill b.control.bill out.length
    gain ≤ max 1 width * 258 - cap ∧
      (0 < gain → a.ring.cells.size = cap ∧ cap < max 1 width * 258) ∧
      (32768 ≤ w → width ≤ 127 → gain = 0) := by
  rw [packetEq] at hit
  obtain ⟨valid,_,step,_⟩ := (Buffer.Batch.succeeds (p := Fused.policy w) ok).mp hit
  have size : out.length ≤ max 1 width * 258 := chunkBound mem valid
  have price := onlyFull ok out.toArray
  rw [pushEq,List.size_toArray] at price
  dsimp only
  rw [step,price]
  split <;> omega

end Deflate

end RCompress.LZ.Reservation.Compact
