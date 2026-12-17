import RCompress.Algorithms.Reservation.CompactRequests
import RCompress.Algorithms.Reservation.BatchAggregate

namespace RCompress.LZ.Reservation.Compact

open Buffer.Batch

def amount (a : Buffer.History) : Chunks → Nat × Nat
  | [] => (0,0)
  | x::xs =>
    let b := Compact.push a x
    let tail := amount b xs
    (work a.control.bill b.control.bill x.size + tail.1,
      saved a.control.bill b.control.bill x.size + tail.2)

theorem totalEq (a : Buffer.History) (chunks : Chunks) :
    (amount a chunks).1 + (amount a chunks).2 = (Buffer.Batch.cost a chunks).requests := by
  induction chunks generalizing a with
  | nil => rfl
  | cons x xs ih =>
    let b := Buffer.Batch.push a x
    have split := (saving a.control.bill b.control.bill x.size).1
    have sum := ih b
    dsimp only [b] at split sum
    simp only [amount,pushEq,Buffer.Batch.cost]
    omega

def capped (w : Nat) (chunks : Chunks) := (chunks.map fun x => min x.size w).sum

theorem volume {a : Buffer.History} {w : Nat} {h : Bytes} {plan : List Nat}
    (ok : Buffer.Holds a w plan h) (xs : Chunks) :
    (amount a xs).1 ≤ (cost a xs).slots + capped w xs ∧
    (amount a xs).1 ≤ xs.length * w := by
  induction xs generalizing h a with
  | nil => simp [amount,cost,capped]
  | cons x xs ih =>
    let b := Buffer.Batch.push a x
    have live := Buffer.Batch.pushed ok x
    have tail := ih live
    have cap : b.control.bill.held ≤ w := live.size.1 ▸ live.size.2.1
    have limit := (saving a.control.bill b.control.bill x.size).2.1
    have clip := clipped a.control.bill b.control.bill x.size
    dsimp only [b] at limit clip cap
    simp only [amount,pushEq,Buffer.Batch.cost,capped,List.map_cons,List.sum_cons,
      List.length_cons,Nat.succ_mul] at tail ⊢
    omega

end RCompress.LZ.Reservation.Compact
