import RCompress.StudyBase
open RCompress Deflate Deflate.Dynamic Deflate.Describe Deflate.Describe.Refit

def path (b : Books) (z : Proposal) : Nat → List Nat
  | 0 => [z.length]
  | n+1 =>
    let y := Refit.step b z
    if y.length < z.length then z.length :: path b y n else [z.length,y.length]

def stable (b : Books) (z : Proposal) : Bool :=
  let x := iterate b z 8
  (Refit.step b x).length == x.length

def text (ns : List Nat) := String.intercalate "-" (ns.map toString)

def report (name : String) (ts : List LZ.Token) : IO Unit := do
  let b := Training.train ts
  let some price := seed b | throw <| IO.userError "no seed"
  let some single := search false 8 b | throw <| IO.userError "no single"
  let some multi := search true 8 b | throw <| IO.userError "no multistart"
  let some probed := explore 8 b | throw <| IO.userError "no probe"
  let some global := Zeros.winner b | throw <| IO.userError "no optimum"
  let seeds := starts b
  let [d,r,a] := seeds.map (fun z => path b z 8) | throw <| IO.userError "missing initial price"
  let onePass := path b price 8
  let calls := onePass.length-1
  let total := d.length+r.length+a.length-3
  let additional := masks.filterMap (probe b)
  let lengths := additional.map (fun q => path b q 8)
  let extraWork := 12 + (lengths.map fun xs => xs.length-1).sum
  let trials := work (b.literals ++ b.distances)
  let payload := PrefixCode.PM.pathCost (PrefixCode.histogram b.literals.length (Training.left ts)) b.literals +
    PrefixCode.PM.pathCost (PrefixCode.histogram b.distances.length (Training.right ts)) b.distances +
    Training.extras ts
  unless global.length ≤ probed.length && probed.length ≤ multi.length && additional.length == 6 && multi.length ≤ single.length && single.length ≤ price.length &&
      (single.bits.length == single.length) && (multi.bits.length == multi.length) do
    throw <| IO.userError "cost inequality"
  let bytes := fun head => (payload+head+10)/8
  let marks := [("menu",price.length,3),("one",single.length,3+calls),("all",multi.length,3+total),
    ("probe",probed.length,3+total+extraWork)]
  let frontier := marks.filter fun (_,bits,passes) => !marks.any fun (_,x,y) =>
    x ≤ bits && y ≤ passes && (x < bits || y < passes)
  let names := String.intercalate "+" (frontier.map Prod.fst)
  IO.println s!"{name},{ts.length},{price.length},{single.length},{multi.length},{global.length},{bytes single.length},{bytes multi.length},{bytes global.length},{calls},{total},{trials},{seeds.all (stable b)},{text d},{text r},{text a},{names},{probed.length},{bytes probed.length},{extraWork},{additional.all (stable b)}"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  IO.println "input,tokens,menu_bits,one_bits,all_bits,best_bits,one_bytes,all_bytes,best_bytes,one_steps,all_steps,trials_per_pass,stable,direct,favor,balanced,frontier,probe_bits,probe_bytes,extra_solves,probes_stable"
  if args.isEmpty then
    report "empty" []
    report "all" ((List.range 256).map fun i => LZ.Token.lit (UInt8.ofNat i))
  if args == ["--stress"] then
    for j in [1:513] do
      let stride := 2*(j%11)+1
      let mut seed := j*997+19
      let mut items := #[]
      let mut previous := 0
      for k in [:256] do
        seed := (48271*seed)%2147483647
        if seed%100 < 7+j%87 then
          if k == 0 || seed%31 ≥ j%30 then previous := (seed/127)%(1+j%49)
          let symbol := UInt8.ofNat ((k*stride+j)%256)
          items := items.push (List.replicate (1+previous) (LZ.Token.lit symbol))
      report s!"cluster-{j}" items.toList.flatten
    return
  if args == ["--holdout"] then
    for j in [1:129] do
      let n := 2 + (j*j*73+151*j)%255
      let ts := (List.range n).flatMap fun i =>
        List.replicate (1 + ((i+7)*j + (i*i+59)*101 + j*j*19)%31)
          (LZ.Token.lit (UInt8.ofNat ((i+11)*(2*j+1)+j*j)))
      report s!"case-{j}" ts
    return
  if args == ["--synthetic"] then
    for n in [1,2,3,4,5,7,9,12,15,16,17,23,31,40,63,64,99,127,128,191,225,255] do
      for stride in [1,29,131] do
        let ts := (List.range n).flatMap fun i =>
          List.replicate (1+(i*7+i*i*3)%19) (LZ.Token.lit (UInt8.ofNat (i*stride)))
        report s!"n{n}-step{stride}" ts
    return
  for file in args do
    let xs := (← IO.FS.readBinFile file).toList
    report ((System.FilePath.mk file).fileName.getD file) ((Training.shortest 65536 16).tokens [] xs)
