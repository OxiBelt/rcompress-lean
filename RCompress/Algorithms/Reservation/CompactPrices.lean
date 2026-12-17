import RCompress.Algorithms.Reservation.CompactLogs

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Trim
open RCompress.LZ.Reservation.Compact Study

variable {q : Settings}

def excess (e : Event) (a : Charge) : Nat :=
  match e.phase with
  | .live _ => if a.grew = 0 then e.chunk-a.held else 0
  | _ => 0

theorem diff (f : Flow q) :
    let price := actual f.state f.drain.state
    Trim.count f.state (drain f).state + excess (observed f) price = price.writes := by
  rw [countEq]
  dsimp only [actual,observed,excess,Flow.out]
  cases phase f.state with
  | unopened | closed => rfl
  | live w =>
    simp only [measured]
    split <;> simp [clip] <;> omega

def writes (f : Flow q) : List Bytes → Nat
  | [] => 0
  | packet::tail =>
    let a := Study.receive f packet
    let b := drain a
    Trim.count a.state b.state + writes b tail

def avoided (rows : List (Event × Charge)) :=
  (rows.map fun p => excess p.1 p.2).sum

theorem charges (f : Flow q) (parts : List Bytes) :
    let rows := record f parts
    Trim.writes f parts + avoided rows = (aggregate rows).writes := by
  induction parts generalizing f with
  | nil => rfl
  | cons x xs ih =>
    have credit := diff (f.feed x)
    have later := ih (f.feed x).drain
    have splice (a : Event × Charge) (rows : List (Event × Charge)) :
        (aggregate (a::rows)).writes = a.2.writes + (aggregate rows).writes := by
      rw [show a::rows = [a]++rows by rfl,Study.append]
      simp [aggregate,Charge.add,Study.zero]
    simp only [record,Trim.writes,Study.receiveEq,drainEq,avoided,List.map_cons,List.sum_cons,
      splice] at later ⊢
    simp only [drainEq] at credit
    omega

theorem measuredSavings (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (parts : List Bytes) :
    let rows := (meter q ctx src ext parts).rows
    Trim.writes (Growth.begin q ctx src ext) parts + avoided rows = (aggregate rows).writes := by
  dsimp only
  rw [(instrument ..).2]
  exact charges _ _

end Trim

end RCompress.Brotli.Growth
