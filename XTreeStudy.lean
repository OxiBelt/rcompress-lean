import RCompress.Formats.Deflate.XTreeModel

open RCompress Deflate Deflate.Describe Transpose LZ Wire

namespace XTreeStudy

def sample (n : Nat) :=
  let literals := (List.range (n+1)).flatMap fun i =>
    List.replicate ((3*i)%7+1) (Token.lit (UInt8.ofNat i))
  let copies := (List.range n).flatMap fun i =>
    List.replicate (i%4+1) (Token.copy (1+(i*1379)%32768) (3+(i*83)%256))
  literals ++ copies

def test (n : Nat) (s : Side) : IO Unit := do
  let ts := sample n
  let b := Training.train ts
  let ws := s.widths b
  let f := widthOf s b ts
  let mut checked := 0
  let mut tie := 0
  let mut maximum := 0
  let baseline := Transpose.size b ts
  let entries := tickets s b
  let brute := (List.range ws.length).foldl (fun count i =>
    count + ((ws.drop (i+1)).filter fun x => x != 0 && ws[i]! != 0 && x != ws[i]!).length) 0
  unless entries.length == brute do throw <| IO.userError "coverage"
  for x in entries do
    if ok : x.Valid b then
      let c := revise b x ok
      let fields := Joint.input c
      let data := body c.ll c.dd ts
      let suffix := low 9 77
      let fee := x.move.delta f
      unless (Dynamic.make .complete c.literals.length fields).isSome &&
          fields == (x.global b).apply (Joint.input b) &&
          readBody c.ll c.dd (ts.length+1) (data++suffix) == some (ts,suffix) &&
          (data.length:Int)-baseline == fee && fee ≥ 0 do throw <| IO.userError "exchange"
      checked := checked+1
      if fee == 0 then tie := tie+1
      maximum := max maximum fee.natAbs
    else throw <| IO.userError "bad proposal"
  let side := if s == .literal then "literal" else "distance"
  IO.println s!"{n},{side},{ts.length},{ws.length},{checked},{tie},{maximum}"
where
  widthOf s b ts := PrefixCode.width (Transpose.weights s b ts)

end XTreeStudy

def main : IO Unit := do
  IO.println "case,side,tokens,widths,swaps,payload_ties,max_loss"
  for n in [0,1,3,5,8,12,19] do
    for s in [Side.literal,Side.distance] do XTreeStudy.test n s
