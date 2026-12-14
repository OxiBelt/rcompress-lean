import RCompress.StudyBase

open RCompress LZ Deflate

def one (name : String) (xs : Bytes) (depth : Nat) : IO Unit := do
  let greedy := Graph.encode limits 65536 depth [] xs
  let solution := Shortest.tokens (Shortest.fast [] xs 65536 depth)
  let g := tallyCost (directCharge fixedPrice 16) greedy
  let opt := tallyCost (directCharge fixedPrice 16) solution
  let before := (g.bits+17)/8
  let after := (opt.bits+17)/8
  unless opt.bits ≤ g.bits && (Packed.block 64 solution).length == after do
    throw <| IO.userError s!"fixed optimum failure {name}"
  IO.println s!"{name},{xs.length},{depth},{greedy.length},{solution.length},{before},{after},{before-after},{g.rounds},{opt.rounds},{g.history},{opt.history}"

def main (args : List String) : IO Unit := do
  IO.println "input,n,depth,greedy_tokens,dp_tokens,greedy_bytes,dp_bytes,saved,greedy_waves16,dp_waves16,greedy_distance,dp_distance"
  if args.isEmpty then
    for n in [1,4,31,251] do
      let xs := (List.range 4096).map (fun i => UInt8.ofNat ((i%n)*77))
      for d in [1,4,16,64] do one s!"period-{n}" xs d
  for file in args do
    let src := (← IO.FS.readBinFile file).toList
    for d in [1,4,16,64] do one ((System.FilePath.mk file).fileName.getD file) src d
