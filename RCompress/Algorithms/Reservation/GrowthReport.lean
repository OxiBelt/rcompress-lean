import RCompress.Algorithms.Reservation.GrowthLoop

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study

variable {q : Settings}

/-- Keep a single consumer and a reversed log. No cursor is retained
    across iterations except the one that feeds the next packet. -/
structure Meter (q : Settings) where
  out : LZ.Buffer
  flow : Flow q
  rev : List (Event × Charge)

def Meter.update (m : Meter q) (input : Bytes) : Meter q :=
  let a := receive m.flow input
  let e := observed a
  let b := a.drain
  ⟨m.out ++ a.out,b,(e,actual a.state b.state)::m.rev⟩

def meter (q : Settings) (ctx : ContextTables) (src : Sources)
    (ext : Bool) (parts : List Bytes) :=
  parts.foldl Meter.update ⟨#[],Growth.begin q ctx src ext,[]⟩

def Meter.output (m : Meter q) := if m.flow.finish then some m.out else none

def Meter.rows (m : Meter q) := m.rev.reverse

theorem readout (parts : List Bytes) (m : Meter q) :
    let z := parts.foldl Meter.update m
    (z.out,z.flow) = m.flow.walk (fun a x => a ++ x) m.out parts ∧
      z.rows = m.rows ++ record m.flow parts := by
  induction parts generalizing m with
  | nil => simp [Flow.walk,record]
  | cons x xs ih =>
    have ⟨eq,rows⟩ := ih (m.update x)
    dsimp only [List.foldl_cons]
    rw [eq,rows]
    simp only [Meter.update,receiveEq,Flow.walk,List.foldl_cons,Growth.send,
      Meter.rows,record,List.reverse_cons,List.append_assoc,List.singleton_append,and_self]

theorem instrument (q : Settings) (ctx : ContextTables) (src : Sources)
    (ext : Bool) (parts : List Bytes) :
    let m := meter q ctx src ext parts
    m.output.map Array.toList = Growth.decode q ctx src ext parts ∧
    m.rows = log q ctx src ext parts := by
  have ⟨result,rows⟩ := readout parts ⟨#[],Growth.begin q ctx src ext,[]⟩
  constructor
  · dsimp only [meter,Meter.output,Growth.decode,consume]
    rw [← result]
  · simpa only [meter,log,Meter.rows,List.reverse_nil,List.nil_append] using rows

end Study

end RCompress.Brotli.Growth
