import RCompress.Formats.Shared.Search.Share.StableOpening

namespace Experiments.LZTieStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

open Shared.Search.Share.Pricing

def run : IO Unit := do
  IO.println "workload,volume,gain,avoidTie,keepTie,avoidChanges,keepChanges,net"
  let inputs : List (List RowLoad) := [alternating,[⟨1,1⟩],[⟨3,1⟩],[⟨6,2⟩],
    [⟨1,1⟩,⟨3,3⟩,⟨5,1⟩],[],[⟨1,0⟩]]
  for (xs,i) in inputs.zipIdx do
    let mut a := false
    let mut b := false
    let mut na := 0
    let mut nb := 0
    let mut done := false
    for k in [:17] do
      let gain := surplus 2 xs k
      let avoid := decide (demanded 2 xs k)
      let keep := decide (sustained 2 xs k)
      if b && !keep then done := true
      unless (!done || !keep) && (avoid == keep || gain == 2) do
        throw <| IO.userError "connected"
      if a != avoid then na := na+1
      if b != keep then nb := nb+1
      a := avoid
      b := keep
      IO.println s!"{i},{k},{gain},{avoid},{keep},{na},{nb},{gain-2}"

end Experiments.LZTieStudy
