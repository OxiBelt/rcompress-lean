import RCompress.Experiments.FourHeaders
import RCompress.Cost.AddressClasses

open RCompress Brotli Resize
namespace BOptStudy

/-- Independently compute byte counts and the contiguous prefix.
    Enumerate every same-mode legal exponent. -/
def price (p : Profile) (n : Nat) (w : Window) : Cost :=
  let old := p.original.wire.length
  let next := w.wire.length
  let right := (next+p.leading+7)/8
  let bytes := right+(n-(old+p.leading+7)/8)
  let writes := if w == p.original then 0 else if old == next then (old+7)/8 else right
  ⟨8*bytes,writes,w.size⟩

def choice (p : Profile) (shared : Bool) (n : Nat) : IO (List Window) := do
  let full := (List.range (if p.original.large then 53 else 15)).map fun i =>
    Window.mk (10+i) p.original.large
  let possible := full.filter fun w =>
    if p.original.size < p.demand then w == p.original else p.demand ≤ w.size
  let all := possible.map (price p n)
  let oracle := all.filter fun v => !all.any fun u => u != v && decide (u.NoWorse v)
  let result := best p shared n
  let hit := result.map (bill p n)
  unless oracle.length == hit.length && oracle.all hit.contains && result.length ≤ 4 do
    throw <| IO.userError s!"frontier {repr p}"
  return result

def synthetic : IO Unit := do
  IO.println "large,queries,one,two,three,four"
  for large in [false,true] do
    let mut hist := Array.replicate 5 0
    let mut n := 0
    for i in [:if large then 53 else 15] do
      let old := Window.mk (10+i) large
      for j in [:count old] do
        for offset in [:8] do
          for place in [0,8,80] do
            let p : Profile := ⟨old,edge old j,place+offset⟩
            let choices ← choice p large 128
            hist := hist.modify choices.length (·+1)
            n := n+1
    IO.println s!"{large},{n},{hist[1]!},{hist[2]!},{hist[3]!},{hist[4]!}"

def vectors (s : Standard) (dir : System.FilePath) (name : String) (bytes expected : Bytes) :
    IO Unit := do
  let src := ordinary s
  let some (p,original) := capture s.context src false expected.length bytes
    | throw <| IO.userError "input"
  unless original == expected do throw <| IO.userError "control"
  let headers ← choice p false bytes.length
  IO.FS.writeBinFile (dir / (name ++ ".bin")) ⟨expected.toArray⟩
  for h in headers do
    let out := emit p bytes h 64
    let cost := bill p bytes.length h
    unless cost.bits == out.length*8 && decode s.context src false expected.length out == some expected do
      throw <| IO.userError "output"
    IO.FS.writeBinFile (dir / (name ++ "-" ++ toString h.bits ++ ".br")) ⟨out.toArray⟩
    IO.println s!"{name},{headers.length},{p.original.bits},{p.demand},{h.bits},{cost.history},{cost.rounds},{out.length}"
    (← IO.getStdout).flush

end BOptStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then return ← BOptStudy.synthetic
  let dir::files := args | throw <| IO.userError "output directory"
  let some std := Brotli.standard | throw <| IO.userError "standard"
  IO.FS.createDirAll dir
  IO.println "input,points,source,demand,chosen,window,rewritten,wire"
  BOptStudy.vectors std dir "sharp" (rawThenMetadata extremal.original [65] []) [65]
  for file in files do
    let data := (← IO.FS.readBinFile file).toList
    let name := (System.FilePath.mk file).fileName.getD file
    for q in ["0","4","6","11"] do
      let raw := (← IO.FS.readBinFile (file ++ "." ++ q ++ ".br")).toList
      BOptStudy.vectors std dir (name ++ "." ++ q) raw data
