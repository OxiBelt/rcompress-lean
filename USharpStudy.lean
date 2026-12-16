import RCompress.Formats.Zstd.Reverse.MergeSharp

open RCompress LZ Zstd Backward Backward.Fuse.Example

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/zstd-combine"
  IO.FS.createDirAll root
  IO.println "case,n,commands,aliases,prediction_bits,actual_bits,price,frame,width4,width8,values"
  for (ts,id) in [(Fuse.Example.before,"before"),(Fuse.Example.after,"after")] do
    let (vs,t) := Anchor.choose initial ts
    let qs := retag (Group.groups 0 ts) vs
    let paid := Search.serialize ts vs
    let offer : Group.Offer := ⟨paid,⟨t,none,Group.tables none qs⟩⟩
    let frame := plainHeader.bytes ++ (offer.block true).bytes
    let options := assignments initial (asks 0 ts)
    unless options.contains (vs,t) &&
        options.all (fun x => paid.length ≤ (Search.serialize ts x.1).length) do
      throw <| IO.userError "minimum"
    for mode in [WindowRule.rfc,.inclusive] do
      unless Zstd.decode (Group.profile mode) data.length frame == some data do
        throw <| IO.userError "frame"
    IO.FS.writeBinFile (root / (id++".zst")) ⟨frame.toArray⟩
    IO.FS.writeBinFile (root / (id++".bin")) ⟨data.toArray⟩
    let issues (w : Nat) := Wave.Direct.Period.cost w 131071 ts
    let sequenceBits := (Zstd.Quotient.tally qs).bits
    let tags := String.intercalate "/" (vs.map toString)
    IO.println s!"{id},{data.length},{qs.length},{options.length},{bits ts},{sequenceBits},{paid.length},{frame.length},{issues 4},{issues 8},{tags}"
