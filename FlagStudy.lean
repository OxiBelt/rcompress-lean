import RCompress.StudyBase
open RCompress Wire Zlib Opening Opening.Direct

def dict := Experiments.Wrappers.dictionary
def plain := "folded checks".toUTF8.toList

def save (directory : System.FilePath) (name : String) (xs : Bytes) : IO Unit :=
  IO.FS.writeBinFile (directory / name) ⟨xs.toArray⟩

def main (args : List String) : IO Unit := do
  let path := args.head?.map System.FilePath.mk
  if let some dir := path then
    IO.FS.createDirAll dir
    save dir "preset.bin" dict
    save dir "message.bin" plain
  IO.println "cmf,flg,exponent,level,preset,check,folded,alternate_flg"
  let mut total := 0
  for i in [:256] do
    let b := UInt8.ofNat i
    match Direct.select b with
    | none => unless i ∉ Direct.flags do throw <| IO.userError "missing flag"
    | some h =>
      unless h.flags == i && i ∈ Direct.flags do throw <| IO.userError "wrong flag"
      let raw := stream h dict plain
      unless decode (some dict) plain.length raw == some plain &&
          ((Direct.scanner (some dict)).read raw).map Prod.fst == some (settings h) do
        throw <| IO.userError "wrapped stream"
      let alias := if h.check == 0 then some (i+31) else if h.check == 31 then some (i-31) else none
      IO.println s!"{h.cmf},{i},{h.info},{h.level},{h.preset},{h.check},{key b},{(alias.map toString).getD "-"}"
      if let some dir := path then save dir s!"{i}.zz" raw
      total := total+1
  unless total == 66 do throw <| IO.userError "wrong total"
