import RCompress.Formats.Brotli.ModeFront
import RCompress.Formats.Brotli.ResizeFront

open RCompress Wire Brotli Bridge

namespace BMenuStudy

def windows (target : Bool) :=
  (List.range 15).map (fun i => Window.mk (10+i) false) ++
    if target then (List.range 53).map (fun i => Window.mk (10+i) true) else []

/-- Price the four possible header widths by separately emitting
    complete streams. The enumeration then uses these byte counts. -/
def totals (rs : List Row) : Array Nat :=
  #[16,18,10,25].map fun n => (serialize ⟨n,n == 25⟩ rs).length

def fee (ns : Array Nat) (w : Window) : Cost :=
  let i := if w.large then 3 else if w.bits == 16 then 0 else if w.bits < 18 then 2 else 1
  ⟨8*ns[i]!,0,w.size⟩

def oracle (ns : Array Nat) (p : Image) (target : Bool) : IO (List Window) := do
  let choices := (windows target).filter fun w =>
    p.source.size == w.size || (p.demand ≤ p.source.size && p.demand ≤ w.size)
  let costs := (choices.map (fee ns)).eraseDups
  let frontier := costs.filter fun c => !costs.any fun d => d != c && decide (d.NoWorse c)
  let hits := Menu.best p target
  let predicts := hits.map (Menu.objective (Menu.key p))
  unless hits.length ≤ 2 && hits.all choices.contains && predicts == hits.map (fee ns) &&
      predicts.length == frontier.length && frontier.all predicts.contains do
    throw <| IO.userError s!"menu {repr p.source} / {p.demand}"
  if let w::_ := hits then
    unless w == Menu.first p && costs.all (fun c => decide ((fee ns w).bits ≤ c.bits+8)) do
      throw <| IO.userError "smallest"
  return hits

def synthetic (std : Standard) : IO Unit := do
  let some long := parse std.context (Brotli.ordinary std) false 18 (Uniform.fill 0 18)
    | throw <| IO.userError "insertion"
  let forms := [long.rows,[Spectrum.ending],[Spectrum.skip true]]
  let tests := [0,1] ++ (List.range 53).flatMap (fun i =>
    let n := (Window.mk (10+i) true).size
    [n-1,n,n+1])
  IO.println "band,target,queries,none,one,two"
  for rs in forms do
    let ns := totals rs
    for target in [false,true] do
      let mut counts := Array.replicate 3 0
      for w in windows true do
        for d in tests do
          let hits ← oracle ns ⟨w,rs,{},d⟩ target
          counts := counts.modify hits.length (·+1)
      IO.println s!"{Spectrum.tag rs % 3},{target},{counts.toList.sum},{counts[0]!},{counts[1]!},{counts[2]!}"

def external (std : Standard) (dir : System.FilePath) (id : String) (large : Bool)
    (source expected : Bytes) : IO Unit := do
  let d := Brotli.ordinary std
  let some p := parse std.context d large expected.length source | throw <| IO.userError "source"
  let prices := totals p.rows
  let hits ← oracle prices p true
  unless !hits.isEmpty do throw <| IO.userError "missing"
  IO.FS.writeBinFile (dir / (id ++ ".bin")) ⟨expected.toArray⟩
  for w in hits do
    let out := serialize w p.rows
    unless decode std.context d true expected.length out == some expected do
      throw <| IO.userError "target"
    IO.FS.writeBinFile (dir / s!"{id}-{w.bits}.br") ⟨out.toArray⟩
    IO.println s!"{id},{large},{hits.length},{source.length},{p.source.size},{p.demand},{w.large},{w.bits},{w.size},{out.length}"
    (← IO.getStdout).flush

end BMenuStudy

def main (args : List String) : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "standard"
  if args.isEmpty then return ← BMenuStudy.synthetic std
  let dir::files := args | throw <| IO.userError "output directory"
  IO.FS.createDirAll dir
  IO.println "input,large,choices,old_bytes,old_window,demand,extended,bits,window,bytes"
  for file in files do
    let data := (← IO.FS.readBinFile file).toList
    let name := (System.FilePath.mk file).fileName.getD file
    for q in ["0","4","6","11","25","30"] do
      let large := q == "25" || q == "30"
      let path := if large then ".research-cache/bjoint-in/" ++ name else file
      let raw := (← IO.FS.readBinFile (path ++ "." ++ q ++ ".br")).toList
      BMenuStudy.external std dir (name ++ "." ++ q) large raw data
