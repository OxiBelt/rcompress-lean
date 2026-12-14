import RCompress.StudyBase

open RCompress Wire PrefixCode Brotli Brotli.Write

namespace Inputs

def probe (d n : Nat) : IO Unit := do
  let ws := Run.Collapse.flat d
  let proposed := Run.FlatCost.header n d
  let expected := Run.FlatCost.size n d
  unless Run.FlatCost.detect ws == some d && proposed.length == expected do
    throw <| IO.userError "flat formula"
  let some (c,[]) := (prefixCode n).run proposed | throw <| IO.userError "flat rejection"
  for i in [:2^d] do
    let bits := high d i
    unless c.word i == bits && c.symbol.run (bits++[false]) == some (i,[false]) do
      throw <| IO.userError s!"wrong word {d} {i}"
  if ! (c.word (2^d)).isEmpty then throw <| IO.userError "inactive"
  if n ≤ 1128 then
    let some bits := Run.Aux.Factor.header n ws | throw <| IO.userError "reference empty"
    unless bits.length == expected do throw <| IO.userError s!"search difference {d} {n}"
    let long := Run.Aux.paddedTo n ws
    unless Run.FlatCost.dispatch n long == some proposed do throw <| IO.userError "trimming"

def sizes : IO Unit := do
  IO.println "depth,symbols,complex,equalLimit,literals,commands,maxDistance"
  for d in [1:16] do
    let count := 2^d
    let extra := fun n => if n ≥ count then toString (Run.FlatCost.size n d) else ""
    for n in ([count,256,704,1128].filter (· ≥ count)).eraseDups do
      probe d n
    IO.println s!"{d},{count},{Run.FlatCost.optimum d},{extra count},{extra 256},{extra 704},{extra 1128}"

def synthetic (d n : Nat) : Bytes :=
  (List.range n).map fun i => UInt8.ofNat (2^d-1-i%(2^d))

def oracle : IO Unit := do
  let some codec := standard | throw <| IO.userError "standard data"
  let mut tested := 0
  let mut cheaper := 0
  let mut strict := 0
  for n in [1:17] do
    for h in [:256] do
      let xs := UInt8.ofNat h :: List.replicate (n-1) (UInt8.ofNat (h/2))
      let selected := Flat.run xs
      let observed := Flat.inspect xs
      let d := observed.width
      let mut prices := []
      let mut lengths := []
      for depth in [1:9] do
        if h ≥ 2^depth then continue
        let book := Flat.atDepth depth
        let wire := Write.write book xs
        lengths := wire.length::lengths
        prices := bookBits book xs::prices
      unless prices.min? == some (bookBits (Flat.choose xs) xs) &&
          lengths.min? == some selected.length &&
          selected == Flat.encode xs && selected.length == observed.price &&
          (Flat.storedOrFlat xs).length == min selected.length (storedSize n) &&
          decompress codec n selected == some xs do
        throw <| IO.userError s!"selector {n} {h} {d}"
      let own := Flat.atDepth (Nat.log2 h+1)
      if bookBits (Flat.choose xs) xs < bookBits own xs then cheaper := cheaper+1
      if selected.length < (Write.write own xs).length then strict := strict+1
      tested := tested+1
  IO.println s!"{tested} flat inputs, {cheaper} strict bit wins, {strict} strict byte wins"

def fixtures (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let some codec := standard | throw <| IO.userError "standard data"
  for d in [1:9] do
    for n in [1,2,3,4,5,16,253,256,257,2114] do
      let xs := synthetic d n
      let base := Flat.run xs
      unless decompress codec n base == some xs do throw <| IO.userError "wire check"
      IO.FS.writeBinFile (dir / s!"d{d}-n{n}.br") ⟨base.toArray⟩
      IO.FS.writeBinFile (dir / s!"d{d}-n{n}.bin") ⟨xs.toArray⟩
end Inputs

def result (path : String) : IO Unit := do
  let xs := (← IO.FS.readBinFile path).toList
  let info := Flat.inspect xs
  let name := (System.FilePath.mk path).fileName.getD path
  let wire := Flat.run xs
  let picked := Flat.storedOrFlat xs
  let raw := storedSize xs.length
  unless info.price == wire.length && picked.length == min wire.length raw do
    throw <| IO.userError "wrong size"
  let any8 := (Write.overhead xs.length + 28+8*xs.length+8)/8
  IO.println "source,bytes,maximum,width,stored,eight,flat,selected"
  IO.println s!"{name},{xs.length},{info.largest},{info.width},{raw},{any8},{wire.length},{picked.length}"

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => Inputs.oracle
  | ["--sizes"] => Inputs.sizes
  | ["--vectors",dir] => Inputs.fixtures dir
  | [file] => result file
  | _ => throw <| IO.userError "FlatStudy --oracle | --sizes | --vectors DIR | file"
