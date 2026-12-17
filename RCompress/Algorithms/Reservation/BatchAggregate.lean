import RCompress.Algorithms.Reservation.BatchAgreement
import RCompress.Algorithms.Reservation.BatchSaving

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

structure Cost where
  slots : Nat
  requests : Nat
  peak : Nat
  deriving DecidableEq, Repr

def cost (a : History) (chunks : Chunks) : Cost :=
  match chunks with
  | [] => ⟨0,0,0⟩
  | x::xs =>
    let b := push a x
    let prior := a.control.bill
    let next := b.control.bill
    let tail := cost b xs
    ⟨writes prior next+tail.slots,work prior next x.size+tail.requests,
      max (transient prior next) tail.peak⟩

variable {a : History} {w : Nat} {plan : List Nat} {h : Bytes}

theorem stepBounds (ok : Holds a w plan h) (xs : Array UInt8) :
    Crosses a.control.bill (push a xs).control.bill :=
  (routed (staged ok xs)).2

theorem through (ok : Holds a w plan h) (xs : Chunks) :
    Crosses a.control.bill (pushAll a xs).control.bill := by
  induction xs generalizing a h with
  | nil => exact Or.inl rfl
  | cons x xs ih => exact (stepBounds ok x).trans (ih (pushed ok x))

theorem peakLimit (ok : Holds a w plan h) : a.control.bill.peak ≤ 2*a.control.bill.held := by
  obtain ⟨issued,_,_,active,eq⟩ := ok.1
  rw [eq]
  cases issued with
  | nil => simp [current,empty]
  | cons x xs =>
    have ⟨lo,hi⟩ := active
    dsimp only [current]
    omega

theorem peakMono (ok : Holds a w plan h) (xs : Chunks) :
    a.control.bill.peak ≤ (pushAll a xs).control.bill.peak := by
  rcases through ok xs with eq|⟨lt,step,_⟩
  · rw [eq];exact Nat.le_refl _
  · have := peakLimit ok
    omega

theorem total (ok : Holds a w plan h) (xs : Chunks) :
    let charge := cost a xs
    let base := a.control.bill.writes
    let endBill := (pushAll a xs).control.bill
    base+charge.slots ≤ endBill.writes ∧
      charge.requests ≤ charge.slots+(flatten xs).length ∧
      charge.peak ≤ endBill.peak := by
  induction xs generalizing a h with
  | nil => simp [cost,pushAll]
  | cons packet xs ih =>
    have next := pushed ok packet
    have reach := stepBounds ok packet
    have bounds := reach.priced
    have work := (exactWork reach packet.size).2
    have prior := peak reach (peakBill next.1)
    have final := ih next
    have higher := peakMono next xs
    simp only [cost,pushAll,List.foldl_cons,flatten,List.flatMap_cons,List.length_append,
      Array.length_toList] at final higher ⊢
    omega

end Batch

end Buffer

end RCompress.LZ.Reservation
