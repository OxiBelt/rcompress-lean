import RCompress.Experiments.TradeSharp

open RCompress Wire Brotli Retention Shared

namespace BWideStudy

def trial (s : Standard) (dir : Option System.FilePath) (n : Nat) (b : Bool) : IO Unit := do
  let input := Sharp.wire b n
  let file := Sharp.file n
  let history := List.replicate (size n) (65 : UInt8)
  let expected := history ++ Sharp.text
  let some p := Selection.plan s b expected.length file.put input
    | throw <| IO.userError "source"
  let exact := (List.range' 10 (n-9)).map fun j => (j,size n-size j)
  unless p.decoded == expected && p.menu == exact do throw <| IO.userError "menu"
  let mut dictBytes := 0
  let mut wireBytes := 0
  for (j,k) in p.menu do
    let some target := p.write file.put input 7 j k | throw <| IO.userError "rewrite"
    let some dict := Shared.File.read b target.dictionary | throw <| IO.userError "dictionary"
    unless Shared.decompress s b target.dictionary expected.length target.stream == some expected &&
        dict.lz.length == k && size j + k == size n do throw <| IO.userError "target"
    dictBytes := dictBytes + target.dictionary.length
    wireBytes := wireBytes + target.stream.length
    if let some path := dir then
      let name := s!"{n}-{b}-{j}"
      let standard := {Brotli.ordinary s with lz := dict.lz.toArray}
      let alt := history ++ "time".toUTF8.toList
      unless decode s.context standard true expected.length target.stream == some alt do
        throw <| IO.userError "standard variant"
      IO.FS.writeBinFile (path / (name ++ ".br")) ⟨target.stream.toArray⟩
      IO.FS.writeBinFile (path / (name ++ ".raw")) ⟨dict.lz.toArray⟩
      IO.FS.writeBinFile (path / (name ++ ".bin")) ⟨alt.toArray⟩
  IO.println s!"{n},{b},{file.lz.length},{input.length},{expected.length},{p.menu.length},{dictBytes},{wireBytes}"
  (← IO.getStdout).flush

end BWideStudy

def main (args : List String) : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "standard"
  let dir := args.head?.map System.FilePath.mk
  if let some path := dir then IO.FS.createDirAll path
  IO.println "top,extended,seed,wire,output,points,dictionary_total,wire_total"
  for n in [10,11,14,17] do
    for b in [false,true] do
      BWideStudy.trial std dir n b
