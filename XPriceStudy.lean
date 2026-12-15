import RCompress.Formats.Deflate.ExchangePrice

open RCompress Deflate Deflate.Describe Transpose LZ

namespace XPriceStudy

def sample (n : Nat) :=
  let run := (List.range (n+1)).flatMap fun i =>
    List.replicate ((3*i+i/7)%9+1) (Token.lit (UInt8.ofNat i))
  let refs := (List.range n).flatMap fun i =>
    List.replicate (i%4+1) (Token.copy (1+(i*1379)%32768) (3+(i*83)%256))
  run ++ refs

def trial (n : Nat) (scramble : Bool) : IO Unit := do
  let ts := sample n
  let old := Training.train ts
  let b ← if scramble then do
      let f := PrefixCode.width (Transpose.weights .literal old ts)
      let some x := (tickets .literal old).minOn? (fun t => -(t.move.delta f))
        | throw <| IO.userError "control"
      if ok : x.Valid old then pure (revise old x ok) else throw <| IO.userError "swap"
    else pure old
  let some design := Zeros.pick (batches (Joint.input b)) | throw <| IO.userError "missing"
  let p := Joint.Raw design.fields
  let base := design.price + Transpose.size b ts
  let prices := (board p b ts).price
  let mut best := base
  let mut edits := 0
  let mut lower := 0
  let mut ties := 0
  for x in pool b do
    if ok : x.Valid b then
      let after := revise b x ok
      let some header := Describe.prepare .complete after design.fields
        | throw <| IO.userError "unavailable"
      let full := header.bits.length+(body after.ll after.dd ts).length
      unless (full:Int)-base == prices x do throw <| IO.userError "price"
      if full < base then lower := lower+1
      if full == base then ties := ties+1
      edits := edits+1
      best := min best full
    else throw <| IO.userError "invalid"
  let output := commit p b ts (Transpose.oracle p b ts)
  let some chosen := Describe.prepare .complete output design.fields
    | throw <| IO.userError "failure"
  let retrained := Transpose.wire output ts - 3
  unless chosen.bits.length + Transpose.size output ts == best && retrained ≤ best && (!scramble || best < base) do
    throw <| IO.userError "oracle"
  IO.println s!"{n},{scramble},{ts.length},{edits},{lower},{ties},{base},{best},{retrained}"
  (← IO.getStdout).flush

end XPriceStudy

def main : IO Unit := do
  IO.println "case,changed,tokens,pairs,better,tied,initial,reference,reoptimized"
  for i in [0,1,3,5,8,12,19,31,39] do XPriceStudy.trial i false
  for i in [12,19,31,39] do XPriceStudy.trial i true
