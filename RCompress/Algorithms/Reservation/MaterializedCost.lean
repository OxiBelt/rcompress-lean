import RCompress.Algorithms.Reservation.BatchSaving
import RCompress.Algorithms.Reservation.InvariantEvents

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study
open Buffer.Batch

/-- Charges refer only to history delivery. Replacement arrays have
    an old-plus-new peak. Stable writes include every request to put. -/
structure Charge where
  grew : Nat
  slots : Nat
  writes : Nat
  held : Nat
  peak : Nat
  deriving Repr, DecidableEq

def zero : Charge := ⟨0,0,0,0,0⟩

def bill (old fresh : Bill) (n : Nat) : Charge :=
  ⟨if old.held < fresh.held then 1 else 0,writes old fresh,work old fresh n,
    fresh.held,transient old fresh⟩

def measured (a b n : Nat) : Charge :=
  if a < b then ⟨1,b,b,b,a+b⟩ else ⟨0,0,n,b,a⟩

def actual (before after : State) : Charge :=
  match phase before with
  | .live _ => measured before.stored.tape.base.cells.size after.stored.tape.base.cells.size
      before.pending.size
  | _ => zero

theorem billEq (x y : Bill) (n : Nat) : measured x.held y.held n = bill x y n := by
  by_cases h : x.held < y.held <;>
    simp [measured,bill,writes,work,transient,Buffer.materialize,h]

def predict (q : Settings) (event : Event) : Charge :=
  match event.phase with
  | .live w =>
    let schedule := q.plan w
    let price := fun n => atDemand (min w n) schedule
    bill (price event.delivered) (price (event.delivered+event.chunk)) event.chunk
  | _ => zero

theorem replacement (x y : Bill) (n : Nat) (le : x.held < y.held) :
    bill x y n = ⟨1,y.held,y.held,y.held,x.held+y.held⟩ := by
  simp [bill,writes,work,transient,Buffer.materialize,le]

theorem stable (x y : Bill) (n : Nat) (eq : x.held = y.held) :
    bill x y n = ⟨0,0,n,y.held,y.held⟩ := by
  simp [bill,writes,work,transient,Buffer.materialize,eq]

theorem transfer {q : Settings} {w : Nat} {c : Buffer.Control} {sent : Bytes} {h : History}
    {b : Bank} (ok : Aligned q c w sent b h) (paid : b.size ≤ q.limit)
    (tail : Nat) (accept : Bool) :
    measured b.tape.base.cells.size (Growth.flush c b).2.tape.base.cells.size b.tape.out.size =
      predict q ⟨.live w,b.delivered,b.tape.out.size,tail,accept⟩ := by
  have updated := (ok.flush paid).reserved.2.2
  rw [List.length_append,Array.length_toList (xs := b.tape.out)] at updated
  rw [ok.reserved.1,(ok.flush paid).reserved.1,billEq]
  simp only [predict,ok.delivered,ok.reserved.2.2,updated]

end Study

end RCompress.Brotli.Growth
