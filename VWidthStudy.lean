import RCompress.Formats.Container.VarintMinimum

open RCompress.Wire Varint.Stream Varint.Stream.RangeTest

def main : IO Unit := do
  IO.println "pending_bytes,first_index,end_exclusive,states,probes,witness_low,witness_high"
  for k in [0:9] do
    let ids := indices k
    unless ids.all (verify k) do throw <| IO.userError "state, spelling or observation"
    let block := 128^k
    IO.println s!"{k},{count k},{count (k+1)},{block},{ids.length},{block},{2*block-1}"
  let x := recover 0
  let y := recover (2^56)
  unless x.val != y.val && (checkpoint x).toNat % 2^56 == (checkpoint y).toNat % 2^56 &&
      observe x.val [1] != observe y.val [1] && observe [] [0] == observe [128] [0] &&
      observe [] [1] != observe [128] [1] do throw <| IO.userError "missing collision"
