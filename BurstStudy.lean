import RCompress.Cost.TicketWork
import RCompress.Experiments.BurstWitness
import RCompress.Cost.OnlineProof
open RCompress Wire Brotli Brotli.Encode

namespace BurstStudy
open Encode.Optimal Optimal.Burst

structure Stats where
  copies : Nat
  scalar : Nat
  factor : Nat
  tickets : Nat
  live : Nat

def measure (shared : Bool) (v : Cache.Live) (rev : List Item) : Stats :=
  let ss := rev.reverse
  let fee := if shared then (Columns.requests {} v.base).length else Work.setup {} v.base
  ⟨ss.length,Work.ordinary {} v ss,fee+Work.menuCost ss,fee,
    (Cache.row v.allowed).selected.length⟩

structure Point where
  limit : Nat
  runs : Nat := 0
  items : Nat := 0
  tickets : Nat := 0
  queries : Nat := 0
  extra : Nat := 0
  packets : Nat := 0

def candidate (runs : Array Stats) (common k : Nat) : Point := Id.run do
  let mut now : Point := { limit := k, queries := common }
  for z in runs do
    if k == 0 || z.copies < k then
      now := {now with queries := now.queries+z.scalar}
    else
      now := ⟨k,now.runs+1,now.items+z.copies,now.tickets+z.tickets,now.queries+z.factor,
        now.extra+8*z.copies+4*z.live,now.packets+z.copies*z.live⟩
  return now

def dominates (a b : Point) :=
  a.queries ≤ b.queries && a.extra ≤ b.extra && a.packets ≤ b.packets &&
    (a.queries < b.queries || a.extra < b.extra || a.packets < b.packets)

def analyze (shared : Bool) (key : String) (ps : List Phrase) (size : Nat) : IO Unit := do
  let trace := Burst.record [] (Cache.initial {}) [] ps
  let mut runs := #[]
  let mut common := 0
  let mut count := 0
  for j in trace.revJobs do
    if !j.rev.isEmpty then runs := runs.push (measure shared j.source j.rev)
    let start := after j.source j.rev
    for i in (Cache.row start.allowed).selected do
      common := common + (options {} (Cache.view start.base i) j.crossing).length
    count := count+1
  if !trace.trailing.isEmpty then runs := runs.push (measure shared trace.last trace.trailing)
  let mut peak := 0
  let mut repeated := 0
  for z in runs do
    peak := max peak z.copies
    repeated := repeated+z.copies
    let cutoff := if shared then 3 else 5
    let minimum := if shared then 6 else 11
    if z.copies ≥ cutoff && z.factor+minimum+12*(z.copies-cutoff) > z.scalar then
      throw <| IO.userError "bound"
  unless count+repeated == ps.length do throw <| IO.userError "coverage"
  let values := [0,1,2,3,4,5,6,8,12,16,24,32,64,128].map (candidate runs common)
  for a in values do
    let keep := !(values.any (dominates · a))
    IO.println s!"{key},{size},{ps.length},{runs.size},{repeated},{peak},{common},{a.limit},{a.runs},{a.items},{a.tickets},{a.queries},{a.extra},{a.packets},{keep}"

def emitTests (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for n in [3,4,5,17,1025,4096] do
    let ps := segment 4 (Work.sample n)
    let source := Late.repeated (4+70*n)
    for (name,mode) in [("basic",Config.mk 0 0),("wide",Config.mk 3 15)] do
      let qs := nearest mode {} ps
      let some base := train .sweep mode qs | throw <| IO.userError "seed"
      let some scored := usingEngine backward mode base ps | throw <| IO.userError "ordinary"
      let some result := usingEngine (engine 1) mode base ps | throw <| IO.userError "burst"
      let wire := result.put 16 source.length
      unless result.price 16 source.length == scored.price 16 source.length &&
          result.bytes 16 source.length == wire.length do throw <| IO.userError "witness"
      IO.FS.writeBinFile (dir / s!"{name}-{n}.br") ⟨wire.toArray⟩
      IO.FS.writeBinFile (dir / s!"{name}-{n}.bin") ⟨source.toArray⟩
      IO.println s!"{name},{n},{source.length},{result.price 16 source.length},{wire.length}"

def file (shared : Bool) (path : String) : IO Unit := do
  let xs := (← IO.FS.readBinFile path).toList
  let name := (System.FilePath.mk path).fileName.getD path
  IO.println "file,minimum,depth,bytes,phrases,runs,equal,longest,common,limit,used,items,tickets,queries,extraEdges,packetCap,frontier"
  for minimum in [3,4] do
    for depth in [1,8,32] do
      let ps := phrases ((greedy 22 minimum 65536 depth).tokens xs)
      let qs := nearest {} {} ps
      let some starter := train .sweep {} qs | throw <| IO.userError "training"
      let some full := usingEngine backward {} starter ps | throw <| IO.userError "solver"
      for k in (if shared then [1,3] else [1,5]) do
        let some done := usingEngine (engine k) {} starter ps | throw <| IO.userError "batch"
        unless done.price 22 xs.length == full.price 22 xs.length do throw <| IO.userError "price"
        if shared then
          let some cached := usingEngine (Columns.accelerated k) {} starter ps
            | throw <| IO.userError "cached"
          unless cached.packets == done.packets && cached.price 22 xs.length == done.price 22 xs.length do
            throw <| IO.userError "table equivalence"
        if done.packets != full.packets then IO.eprintln s!"tied path changed at {name} {minimum} {depth} {k}"
      analyze shared s!"{name},{minimum},{depth}" ps (full.bytes 22 xs.length)

end BurstStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--vectors",dir] => BurstStudy.emitTests dir
  | ["--shared",path] => BurstStudy.file true path
  | [path] => BurstStudy.file false path
  | _ => throw <| IO.userError "BurstStudy --vectors DIR | [--shared] file"
