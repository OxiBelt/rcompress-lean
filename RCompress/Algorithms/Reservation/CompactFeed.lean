import RCompress.Algorithms.Reservation.CompactDrain

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Trim
open RCompress.LZ.Reservation.Compact Study

variable {q : Settings} {α : Type}

def send (sink : α → LZ.Buffer → α) (p : α × Flow q) (input : Bytes) : α × Flow q :=
  let next := Study.receive p.2 input
  (sink p.1 next.out,drain next)

theorem sendEq (sink : α → LZ.Buffer → α) (p : α × Flow q) (input : Bytes) :
    Trim.send sink p input = Growth.send sink p input := by
  simp only [Trim.send,drainEq,Study.receiveEq,Growth.send]

def consume (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (sink : α → LZ.Buffer → α) (initial : α) (parts : List Bytes) : Option α :=
  let last := parts.foldl (Trim.send sink) (initial,Growth.begin q ctx src ext)
  if last.2.finish then some last.1 else none

theorem consumeEq (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (sink : α → LZ.Buffer → α) (initial : α) (parts : List Bytes) :
    Trim.consume q ctx src ext sink initial parts =
      Growth.consume q ctx src ext sink initial parts := by
  have eq : @Trim.send q α sink = @Growth.send q α sink := by
    funext state input;exact sendEq ..
  simp only [Trim.consume,Growth.consume,eq,Flow.walk]
  rfl

theorem fused (q : Settings) (ctx : ContextTables) (src : Sources) (ext : Bool)
    (value : Bytes → α) (sink : α → LZ.Buffer → α) (law : Extends value sink)
    (parts : List Bytes) :
    Trim.consume q ctx src ext sink (value []) parts =
      (Brotli.decode ctx src ext q.limit parts.flatten).map value := by
  rw [consumeEq,consumer law,Growth.same]

end Trim

end RCompress.Brotli.Growth
