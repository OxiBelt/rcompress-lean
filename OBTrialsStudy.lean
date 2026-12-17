import RCompress.Algorithms.Reservation.CanterburyPlans

open RCompress RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open RCompress.Brotli RCompress.Brotli.Rolling RCompress.Brotli.Growth
open RCompress.Brotli.Growth.Study

namespace CanterburyPlans

def header := "file,quality,input,output,width,calls,firstInput,maxOfferedBits,peakOut,reofferedBits,endBits,liveBytes,lastBytes,budget,policy,grew,slots,writes,held,peak,excess,front"

def label : Strategy → String
  | .terminal => "terminal"
  | .minimax => "minimax"
  | .powers => "powers"

def report (s : Standard) (name quality : String) (raw wire : LZ.Buffer)
    (widths : List Nat) : IO Unit := do
  for width in widths do
    let parts := Growth.Study.packets width wire.toList
    let m := meter ⟨.powers,raw.size⟩ s.context (ordinary s) false parts
    unless m.output == some raw && m.flow.state.stored.tape.base.cells.isEmpty do
      throw <| IO.userError s!"incomplete {name} {quality} {width}"
    let rows := m.rows
    unless rows.length == parts.length && parts.flatten == wire.toList do
      throw <| IO.userError "input"
    let mut position := 0
    let mut first := 0
    let mut offered := 0
    let mut pending := 0
    let mut carry := 0
    let mut repeated := 0
    let mut live := 0
    let mut last := 0
    for (part,e,_) in parts.zip rows do
      position := position+part.length
      if first == 0 && e.chunk > 0 then first := position
      offered := max offered (carry + 8*part.length)
      repeated := repeated+carry
      carry := e.unread
      pending := max pending e.chunk
      if let .live _ := e.phase then live := live+e.chunk
      if e.phase == .closed then last := last+e.chunk
    unless live+last == raw.size && carry == m.flow.suffix.length do
      throw <| IO.userError "accounting"
    let info := s!"{name},{quality},{wire.size},{raw.size},{width},{rows.length},{first},{offered},{pending},{repeated},{carry},{live},{last}"
    for k in [raw.size,max 1100000 raw.size] do
      let quotes := policies.map fun p =>
        let estimated := applyPolicy ⟨p,k⟩ rows
        let extra := estimated.foldl (fun n pair =>
          match pair.1.phase with
          | .live _ => if pair.2.grew == 0 then n+(pair.1.chunk-pair.2.held) else n
          | _ => n) 0
        (p,aggregate estimated,extra)
      let selection := Growth.Study.choose k rows
      for (p,c,extra) in quotes do
        unless extra ≤ c.writes && c.held ≤ k && c.held ≤ 2*live &&
            c.slots ≤ 4*live && c.peak ≤ 3*live && c.writes ≤ c.slots+live do
          throw <| IO.userError "resource"
        if k == raw.size && p == .powers then
          unless aggregate rows == c do throw <| IO.userError "materialization"
        let dominated := quotes.any fun q => decide (q.2.1.Weak c) && q.2.1 != c
        unless selection.contains p == !dominated do throw <| IO.userError "selection"
        IO.println s!"{info},{k},{label p},{c.grew},{c.slots},{c.writes},{c.held},{c.peak},{extra},{selection.contains p}"
    (← IO.getStdout).flush

def file (s : Standard) (path : String) : IO Unit := do
  let raw := (← IO.FS.readBinFile path).data
  let name := (System.FilePath.mk path).fileName.getD path
  for quality in [0,4,6,11] do
    let bytes := (← IO.FS.readBinFile s!"{path}.{quality}.br").data
    report s name (toString quality) raw bytes [64,512,4096,16384]

def controls (s : Standard) : IO Unit := do
  let raw := (← IO.FS.readBinFile "LICENSE").data
  report s "LICENSE" "stored" raw (store raw.toList).toArray [512,4096]
  let w : Window := ⟨10,false⟩
  for n in [7,257,1008,4000] do
    let data := List.replicate n (117 : UInt8)
    let chunk := fun i =>
      let h := if i == 0 then w.wire else []
      Wire.pack (h ++ rawBlock h.length data)
    let wire := ((List.range 4).flatMap chunk) ++ Wire.pack Brotli.stop
    report s s!"repeat-{n}" "stored" (Array.replicate (4*n) 117) wire.toArray
      [n+4,2*n+8,wire.length]

end CanterburyPlans

def main (args : List String) : IO Unit := do
  let some std := standard | throw <| IO.userError "standard"
  IO.println CanterburyPlans.header
  if args.isEmpty then CanterburyPlans.controls std
  else for path in args do CanterburyPlans.file std path
