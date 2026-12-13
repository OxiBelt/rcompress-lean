import Checks.Common

namespace Checks
open RCompress LZ Tape

def observed (a b : Except Fault (Bytes × State)) : Bool :=
  match a,b with
  | .error e,.error f => e == f
  | .ok x,.ok y => x == y
  | _,_ => false

def rings : IO Unit := do
  let mut comparisons := 0
  for w in [0,1,2,3,4,7,8,15] do
    let p : Limits := ⟨w,1,32⟩
    for h in [[],[1,2,3],(List.range 27).map UInt8.ofNat] do
      let mut r := Ring.start w h
      let mut before := h
      for k in [0,1,2,7,17,3,1,32] do
        let part := (List.range k).map (fun i => UInt8.ofNat (k*23+i))
        r := r.commit part.toArray
        before := before ++ part
        verify "wrap and replacement" (r.retained == retain w before && r.cells.size == w &&
          r.cursor < max 1 w && r.used == min w before.length)
      for d in [0,1,2,3,5,7,8,15,16] do
        for n in [0,1,2,4,8,17,32,33] do
          let ts := [Token.lit 1,.lit 2,.copy d n,.copy 3 7,.lit 9]
          for budget in [1,10,47] do
            let expected := feed p (start p h budget) ts
            for cut in [:ts.length+1] do
              let chunks := [(splitEngine,ts.take cut),(serialEngine,[]),(vectorEngine 5,ts.drop cut)]
              let actual := transmit p (openSession p h budget) chunks
              verify "token errors, history, outputs" (observed (observe actual) expected)
              comparisons := comparisons+1
  let p := Deflate.limits
  let h := (List.range 32769).map fun i => UInt8.ofNat (i*37)
  let ts := [Token.copy 32768 258,.lit 0,.copy 260 258,.copy 1 258,.copy 32768 3]
  let ref := feed p (start p h 778) ts
  for cap in [258,259,516,777,778] do
    let chunks := packetsOf cap ts
    verify "cap" (chunks.flatten == ts && chunks.all (fun c => (account c).size ≤ cap))
    for engine in [splitEngine,serialEngine,vectorEngine 0,vectorEngine 16,vectorEngine 257] do
      verify "window endpoints" (observed (observe (batched p h 778 cap engine ts)) ref)
  IO.println s!"ring and packet replay, {comparisons} mixed-strategy splits and full distances passed"

end Checks
