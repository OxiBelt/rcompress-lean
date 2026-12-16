import RCompress.Formats.Zstd.Reverse.MergeCharge

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "n,paths,old_assignments,non_normal,deleted,total_lower,actual,exact_lower"
  for n in [7:12] do
    let mut paths := 0
    let mut assignmentsCount := 0
    let mut changed := 0
    let mut deleted := 0
    let mut lower := 0
    let mut paid := 0
    let mut exactCount := 0
    for i in [:2^n] do
      let v := (List.range n).map fun j => UInt8.ofNat (i/2^j%2)
      for ts in LZ.enumerate Group.limits [] v do
        paths := paths+1
        let all := assignments initial (asks 0 ts)
        assignmentsCount := assignmentsCount+all.length
        if Anchor.normal ts then continue
        let us := Fuse.fold ts
        let floor := Fuse.saving ts us
        let offer := Fuse.offer noTracks ts
        let best := (all.map fun z => (Search.serialize ts z.1).length).min?.getD 0
        unless offer.payload.length+floor ≤ best && floor > 0 &&
            Zstd.decode (Group.profile .rfc) n (plainHeader.bytes++(offer.block true).bytes) == some v do
          throw <| IO.userError "offer"
        changed := changed+1
        deleted := deleted+Fuse.drop ts us
        lower := lower+floor
        paid := paid+(best-offer.payload.length)
        if offer.payload.length+floor == best then exactCount := exactCount+1
    IO.println s!"{n},{paths},{assignmentsCount},{changed},{deleted},{lower},{paid},{exactCount}"
