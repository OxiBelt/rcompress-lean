import RCompress.Cost.ChargeMinimum
open RCompress Container Container.Access Wire

namespace CMinimumStudy

def bytes (raw : Bool) (p c b d n : Nat) :=
  let header : Bytes := if raw then Pad.field b (2+n)++[1,0]
    else Pad.field b (2+d)++[1,2]++Pad.field d n
  Pad.field p 5++Pad.field c header.length++header

def test (raw : Bool) : IO Unit := do
  let mut checks := 0
  let mut worst := 0
  let mut shared := 0
  for p in [1:10] do
    for c in [1:10] do
      for b in [1:10] do
        for d in [1:(if raw then 2 else 10)] do
          let gap := 128^((if raw then b else d)-1)
          let possible := p+c+b+(if raw then 0 else 2+d)
          let before := bytes raw p c b d 0
          let after := bytes raw p c b d gap
          unless before.length == after.length &&
              before.take (possible-1) == after.take (possible-1) &&
              before.take possible != after.take possible do
            throw <| IO.userError "separation"
          for (wire,price) in [(before,0),(after,gap)] do
            let s := Region.entire (wire++[91,128,0]).toArray
            let some (r,n) := wide s | throw <| IO.userError "entry"
            let parser := if raw then Prefix.withoutCodec else hint
            let some (pair,size) := s.probe parser possible | throw <| IO.userError "read"
            unless pair == (price,n) && n == wire.length && size == possible &&
                r.charge == price && quoteEntry s == some pair do throw <| IO.userError "amount"
          worst := max worst possible
          shared := shared+(possible-1)
          checks := checks+1
  IO.println s!"{raw},{checks},{worst},{shared}"

end CMinimumStudy

def main : IO Unit := do
  IO.println "raw_known,pairs,maximum,common_bytes"
  CMinimumStudy.test false
  CMinimumStudy.test true
