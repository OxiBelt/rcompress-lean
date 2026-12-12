import Checks.Common

namespace Checks
open RCompress LZ Zstd Group Zstd.Estimate

def zstdPrice : IO Unit := do
  for n in [3:131073] do
    verify "match price specialization" (fastLength n == lengthFee n)
  let mut previous := 0
  for d in [1:131072] do
    let next := offsetFee d
    verify "distance price is monotone" (previous ≤ next)
    previous := next
  let full := Estimate.source 131072 1 131071
  let fullWire := masked true full
  let mut paths := 0
  for xs in Experiments.boundedWords 9 do
    let candidates := enumerate Group.limits [] xs
    let selected := score full xs
    let optimum := trial Estimate.oracle xs
    for ts in candidates do
      verify "score optimum" (selected ≤ Bellman.sum price ts)
      verify "wire optimum" (optimum ≤ serialized ts)
      paths := paths + 1
    let wire := Group.frame fullWire 131072 xs
    let exact := Group.frame (engine Estimate.oracle false) 131072 xs
    verify "oracle bound" (23*wire.length + 12 ≤ 25*exact.length + 113)
    verify "a posteriori certificate" (6 + Estimate.lower xs true selected ≤ exact.length)
    verify "bounded decode" (Zstd.decode http xs.length wire == some xs)
  IO.println s!"checked {paths} Zstandard parses, 131070 length prices and 131071 distance prices"
  let witness := Experiments.PriceLoss.binary
  verify "15 byte witness" (trial Estimate.oracle witness == 14 && trial full witness == 15)
  let ordinary := Group.greedy 31 16
  let simple := Estimate.source 258 31 16
  for xs in [witness,Experiments.PriceLoss.bytes,Experiments.BlockSwitch.source,
      (List.range 2128).map fun i => UInt8.ofNat ((i/7+i/11)%3)] do
    for b in [8,16,47,4096] do
      let offer := masked true simple
      let combo := portfolio offer (masked true ordinary)
      let wire := Group.frame combo b xs
      verify "portfolio code" (Zstd.decode http xs.length wire == some xs)
      verify "portfolio guarantee" (wire.length ≤ (Group.frame (engine simple false) b xs).length &&
        wire.length ≤ (Group.frame (engine ordinary false) b xs).length)
  IO.println "Zstandard estimate, price tie and portfolio checks passed"

end Checks
