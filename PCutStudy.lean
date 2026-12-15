import RCompress.Experiments.BidCut
import RCompress.Oracle.LengthVectors

open RCompress PrefixCode PrefixCode.Bid

namespace PCutStudy

def small (b n : Nat) : IO Unit := do
  let grid := PM.vectors 3 n
  let mut linear := 0
  let mut binary := 0
  let mut slack := 0
  let mut top := 0
  let mut layers := 0
  for xs in grid do
    let (p,k) := quick b xs
    let mut v := 0
    while v < atLevel (peak xs) b && !goal b xs v do v := v+1
    let cap := b+(peak xs).log2+1
    let live := need b p xs
    unless p == v && find b xs == (p,k) && goal b xs p && (p == 0 || !goal b xs (p-1)) &&
        k ≤ cap && xs.all (fun f => shifted b p f == choose b p f) do throw <| IO.userError "cut"
    binary := binary+k
    linear := linear+(min (v+1) (atLevel (peak xs) b))
    slack := slack + (2^b-live)
    if live < 2^b then layers := layers+1
    top := max top k
  IO.println s!"{b},{n},{grid.length},{linear},{binary},{top},{slack},{layers}"

end PCutStudy

def main : IO Unit := do
  IO.println "depth,leaves,profiles,linear,bisect,maximum,unfilled,partial"
  for b in [1:6] do
    for n in [2:7] do
      if n ≤ 2^b then PCutStudy.small b n
