import RCompress.Formats.Zstd.Reverse.MergeAmbiguity

open RCompress Zstd Backward Backward.Fuse.Tie

def hex (xs : Bytes) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.ofList (xs.flatMap fun x =>
    [digits[x.toNat/16]?.getD '?',digits[x.toNat%16]?.getD '?'])

def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.headD ".lake/zstd-price-tie"
  IO.FS.createDirAll root
  IO.println "value,scaled,payload,frame,issues,repeat1,repeat2,repeat3,hex"
  for (vs,last) in assignments initial (asks 0 Fuse.Tie.path) do
    let v := vs[1]?.getD 0
    let qs := retag (Group.groups 0 Fuse.Tie.path) vs
    let body := Search.serialize Fuse.Tie.path vs
    let offer : Group.Offer := ⟨body,⟨last,none,Group.tables none qs⟩⟩
    let bytes := plainHeader.bytes++(offer.block true).bytes
    unless last == Fuse.Tie.finish && 107 ≤ paid Fuse.Tie.path vs &&
        body.length == paid Fuse.Tie.path vs / 8 do throw <| IO.userError "price"
    for rule in [WindowRule.rfc,.inclusive] do
      unless Zstd.decode (Group.profile rule) source.length bytes == some source do
        throw <| IO.userError "decode"
    IO.FS.writeBinFile (root / s!"{v}.zst") ⟨bytes.toArray⟩
    IO.FS.writeBinFile (root / s!"{v}.bin") ⟨source.toArray⟩
    let issues := LZ.Wave.Direct.Period.cost 4 131071 Fuse.Tie.path
    IO.println s!"{v},{paid Fuse.Tie.path vs},{body.length},{bytes.length},{issues},{last.first},{last.second},{last.third},{hex bytes}"
