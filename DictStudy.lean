import RCompress.Formats.Zstd.Decoder
import RCompress.Experiments.DictCounter
import RCompress.Experiments.ShortWeight
import RCompress.Formats.Zstd.FSE.PackedBridge
import RCompress.Formats.Zstd.Dict.DictFlat

open RCompress Wire Zstd

namespace DictStudy

/-- Maximal number of explicit weights obtainable from two payload
    bytes. Rank by remaining bit count then sum of state indices.
    Ignore Kraft feasibility, making this an upper bound even if the
    longest word does not correspond to an actual Huffman tree. -/
def longest (t : FSE.Table) : IO Nat := do
  let size := t.cells.size
  let extra := 15-2*t.log
  let key := fun i j b => (b*size+i)*size+j
  let mut values := Array.replicate ((extra+1)*size*size) 0
  let mut best := 0
  for bits in [:extra+1] do
    for sum in [:2*size-1] do
      for i in [sum+1-size:min size (sum+1)] do
        let j := sum-i
        let rule := t.cells[i]!.interval
        let mut length := 0
        if rule.width > bits then
          length := 2
        else
          for k in [rule.base:rule.base+2^rule.width] do
            if k ≥ size || (rule.width == 0 && k ≥ i) then throw <| IO.userError "bad dependency"
            let prior := values[key j k (bits-rule.width)]!
            unless prior > 0 do throw <| IO.userError "unfilled child"
            length := max length (prior+1)
        best := max best length
        values := values.set! (key i j bits) length
  return best

def oracle : IO Unit := do
  IO.println "log,spellings,distributions,longest"
  for log in [5,6] do
    let mut all : Array FSE.Description := #[]
    let mut words := 0
    for x in [:65536] do
      let bytes := little 2 x
      let some (d,[]) := FSE.readDescription 6 12 bytes | continue
      if d.log != log then continue
      let some (t,[]) := FSE.Fields.readTable 6 (some 12) bytes | throw <| IO.userError "table"
      unless t == FSE.build log d.weights do throw <| IO.userError "mismatch"
      words := words+1
      if !all.contains d then all := all.push d
    let mut best := 0
    for d in all do
      best := max best (← longest (FSE.build d.log d.weights))
    unless best < 255 && best > 0 do throw <| IO.userError "capacity"
    IO.println s!"{log},{words},{all.size},{best}"

def vectors (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let save (name : String) (data : Bytes) := IO.FS.writeBinFile (dir / name) ⟨data.toArray⟩
  IO.println "name,content,id,wire,rfc,inclusive"
  let mut n := 0
  for size in [8,9,64,256,2048] do
    let bytes := (List.range size).map fun i => UInt8.ofNat (i*29+17)
    let sample := bytes.drop (size/2) ++ bytes.take (size/2) ++ bytes
    save s!"source-{size}.bin" sample
    for id in [1,255,256,32767,32768,43013,65535,65536,2147483648,4294967295] do
      let c := Dict.simple id bytes
      let some ordinary := Dict.encode .rfc c Dict.standard | throw <| IO.userError "standard"
      let small := Dict.make id bytes
      unless ordinary.length == 123+size && small.length == 89+size do throw <| IO.userError "cost"
      for rule in [WindowRule.rfc,.inclusive] do
        for wire in [small,ordinary] do
          let some d := readDictionary rule wire | throw <| IO.userError "readback"
          unless d.id == id && d.content == bytes && d.tracks.repeats == initial &&
              d.tracks.tables == some Seq.defaults &&
              d.tracks.tree.map Huffman.Book.widths == some (List.replicate 256 8) do
            throw <| IO.userError "components"
      if id == 43013 then
        for (key,wire) in [("short",small),("ordinary",ordinary)] do
          save s!"{key}-{size}.dict" wire
          IO.println s!"{key}-{size},{size},{id},{wire.length},true,true"
      n := n+1
  for length in [:8] do
    let xs : Bytes := List.replicate length 99
    unless (Dict.encode .inclusive (Dict.simple 1 xs) Dict.standard).isNone do
      throw <| IO.userError "short content"
  for id in [0,2^32] do
    unless (Dict.encode .rfc (Dict.simple id (List.replicate 8 0)) Dict.standard).isNone do
      throw <| IO.userError "bad identifier"
  let c := Dict.Example.content
  for (name,s) in [("larger",Dict.Example.long),("smaller",Dict.Example.short)] do
    let bytes := c.emit s
    let r := (readDictionary .rfc bytes).isSome
    let i := (readDictionary .inclusive bytes).isSome
    unless r == (name == "larger") && !i do throw <| IO.userError "counterexample"
    save s!"{name}.dict" bytes
    IO.println s!"{name},{c.data.length},{c.id},{bytes.length},{r},{i}"
  unless Dict.best .rfc c [Dict.Example.short,Dict.Example.long] == some Dict.Example.long do
    throw <| IO.userError "selection"
  IO.eprintln s!"{n} dictionary settings verified"

def trees (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (name,tree,first) in [("limit5",Huffman.WeightBound.word5,186),
      ("limit6",Huffman.WeightBound.word6,252),("uniform",Huffman.WeightBound.bytes,0)] do
    let some (book,[]) := Huffman.readBook tree | throw <| IO.userError "tree"
    for four in [false,true] do
      let plain := (List.range 128).map fun i =>
        if first == 0 then UInt8.ofNat (2*i+1) else UInt8.ofNat (first+i%2)
      let data := Literals.fresh book tree four plain ++ [0]
      let frame := plainHeader.bytes ++ (Block.mk true 2 data.length data).bytes
      unless Zstd.decode http plain.length frame == some plain do throw <| IO.userError "decode"
      IO.FS.writeBinFile (dir / s!"{name}-{four}.zst") ⟨frame.toArray⟩
      IO.FS.writeBinFile (dir / s!"{name}-{four}.bin") ⟨plain.toArray⟩
      IO.println s!"{name},{four},{book.widths.length},{tree.length},{frame.length}"

end DictStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => DictStudy.oracle
  | ["--trees",dir] => DictStudy.trees dir
  | ["--vectors",dir] => DictStudy.vectors dir
  | _ => throw <| IO.userError "DictStudy --oracle | --vectors DIR | --trees DIR"
