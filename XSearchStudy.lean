import RCompress.Formats.Deflate.ExchangeWindow

open RCompress Deflate Deflate.Describe Transpose LZ Wire

namespace XSearchStudy

def trial (name : String) (b : Dynamic.Books) (ts : List Token) : IO Unit := do
  let some fresh := Zeros.pick (batches (Joint.input b)) | throw <| IO.userError "prices"
  let p := Joint.Raw fresh.fields
  let score := (board p b ts).price
  let direct := pool b
  let filtered := Sweep.candidates p b ts
  let full := Transpose.oracle p b ts
  let fast := Sweep.solve p b ts
  let a := commit p b ts full
  let c := commit p b ts fast
  let count := (Sweep.run p b ts .literal).admitted+(Sweep.run p b ts .distance).admitted
  let n := (Joint.input b).length
  let best := fun r => (Option.map score r).getD 0
  let solid := fun x : Ticket => decide (x.Valid b)
  let before := Transpose.objective p b ts
  let after := Transpose.objective p c ts
  unless filtered.all solid && best full == best fast &&
      after == Transpose.objective p a ts && after ≤ before &&
      count ≤ n && filtered.length ≤ 17*n &&
      direct.all (fun x => best fast ≤ score x) do throw <| IO.userError "frontier"
  let tail := low 9 119
  let bits := body c.ll c.dd ts
  unless readBody c.ll c.dd (ts.length+1) (bits++tail) == some (ts,tail) do
    throw <| IO.userError "tokens"
  IO.println s!"{name},{n},{direct.length},{filtered.length},{count},{before-after},{full == fast}"
  (← IO.getStdout).flush

end XSearchStudy

def main : IO Unit := do
  IO.println "book,widths,legal,scored,entered,frozen_saving,same_ticket"
  XSearchStudy.trial "dense" Dynamic.dense [.lit 255,.copy 1 257]
  for n in [0,1,2,4,8,16,32,64,128,192,255] do
    let ts := (List.range (n+1)).flatMap fun i =>
      List.replicate ((i*11+i/3)%13+1) (Token.lit (UInt8.ofNat i)) ++
      [Token.copy (1+(i*139)%32768) (3+i)]
    XSearchStudy.trial s!"trained-{n}" (Training.train ts) ts
