import RCompress.Experiments.HttpMigration

open RCompress Zstd Retarget

def main (args : List String) : IO Unit := do
  let [output] := args | throw <| IO.userError "output directory"
  let dir := System.FilePath.mk output
  IO.FS.createDirAll dir
  IO.println "start,target,wire,position,demand,feasible,window,bytes"
  for dict in [false,true] do
    let name := if dict then "dictionary" else "direct"
    let old := Boundary.source dict
    let p := Boundary.policy dict
    let n := httpMax+3
    unless old.length == 274 do throw <| IO.userError "length"
    IO.FS.writeBinFile (dir / (name ++ ".old")) ⟨old.toArray⟩
    if dict then IO.FS.writeBinFile (dir / (name ++ ".dict")) ⟨Boundary.seed.toArray⟩
    let tail : ByteArray := if dict then ⟨#[104,0,0]⟩ else ⟨#[0,0,0]⟩
    IO.FS.writeBinFile (dir / (name ++ ".bin")) (ByteArray.mk (Array.replicate httpMax 0) ++ tail)
    for (label,mode) in [("rfc",some WindowRule.rfc),("inclusive",some .inclusive),("both",none)] do
      let g := internet mode
      let some a := Dispatch.checked p g n old | throw <| IO.userError "invalid source"
      let want := Boundary.permits dict mode
      unless a.request.count == n && a.migrate.isSome == want &&
          (a.headers anyForm).isEmpty == !want do
        throw <| IO.userError "wrong admission"
      let window := if want then a.chosen.meaning.window else 0
      let size := (a.migrate.map List.length).getD 0
      if let some data := a.migrate then
        unless window == httpMax && size == 274 && data.drop 6 == old.drop 6 do
          throw <| IO.userError "wrong rewrite"
        for rule in [WindowRule.rfc,.inclusive] do
          let target := g.apply p rule
          let outcome := Dispatch.checked target g n data
          unless outcome.isSome == Boundary.permits dict (some rule) &&
              (Dispatch.checked target g (n-1) data).isNone do
            throw <| IO.userError "target admission"
        IO.FS.writeBinFile (dir / (name ++ ".zst")) ⟨data.toArray⟩
      IO.println s!"{name},{label},{old.length},{n},{a.request.need},{want},{window},{size}"
