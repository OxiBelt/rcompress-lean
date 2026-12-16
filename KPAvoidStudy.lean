import RCompress.Formats.Zstd.Templates.BypassPricing

open RCompress Zstd Templates
def main : IO Unit := do
  IO.println "parser,origin,bytes,requested,frame,same"
  for (src,id) in [Group.identity,Group.greedy 64 2].zipIdx do
    for first in [0,48,86,176,240] do
      let xs := (List.range 190).map (fun i => UInt8.ofNat (first+(i*7+i/13)%16))
      for n in [31,48,128,256] do
        let baseline := Templates.frame plain src n xs
        let v := Templates.build plain src n xs
        unless v == baseline && Zstd.decode (Group.profile .rfc) xs.length v == some xs do
          throw <| IO.userError "substitution"
        IO.println s!"{id},{first},{xs.length},{n},{v.length},true"
