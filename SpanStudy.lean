import RCompress.Cost.BlockAlphabet

open RCompress Wire Zstd FSE

namespace SpanStudy

/-- Exact maximum number of described positions at a bit budget,
    computed over signed transitions and individual zero runs.
    A zero run with j two-bit digits covers at most 3*j positions. -/
def oracle (height cap : Nat) : Array Nat := Id.run do
  let total := 2^height
  let atIndex := fun bits mass needed => (bits*(total+1)+mass)*3+needed
  let mut best := Array.replicate ((cap+1)*(total+1)*3) 0
  for bits in [:cap+1] do
    best := best.set! (atIndex bits 0 0) 1
    for mass in [1:total+1] do
      let h := Nat.log2 (mass+1)
      let cut := 2^(h+1)-(mass+2)
      for needed in [:3] do
        let mut value := 0
        for x in [:mass+2] do
          let price := if x < cut then h else h+1
          if bits < price then continue
          if x == 1 then
            for digits in [1:(bits-price)/2+1] do
              let child := best[atIndex (bits-price-2*digits) mass needed]!
              if child > 0 then value := max value (child+3*digits)
          else
            let rest := if x == 0 then mass-1 else mass-(x-1)
            let child := best[atIndex (bits-price) rest (needed-1)]!
            if child > 0 then value := max value (child+1)
        best := best.set! (atIndex bits mass needed) value
  return (List.range (cap+1)).toArray.map fun bits => best[atIndex bits total 2]!

def tight : IO Unit := do
  let all := (List.range 4).map fun i => oracle (5+i) (8*16-4)
  IO.println "bytes,log5,log6,log7,log8,max,formula"
  for b in [1:17] do
    let sizes := all.map fun results => results[8*b-4]!-1
    let result := sizes.max?.getD 0
    unless result == symbolBudget b do throw <| IO.userError "dynamic program"
    IO.println s!"{b},{sizes[0]!},{sizes[1]!},{sizes[2]!},{sizes[3]!},{result},{symbolBudget b}"

def custom (xs : Bytes) : Bytes :=
  let data := [0,1,236] ++ xs ++ [32]
  let last : Block := ⟨true,2,data.length,data⟩
  plainHeader.bytes ++ Wide.initialBlock.bytes ++ Wide.setup.bytes ++ last.bytes

def two (top : Nat) : Option (Bytes × Bytes) := do
  let d : Description := ⟨5,[30,1]++List.replicate (top-2) 0++[-1]⟩
  let ts := Seq.Triple.mk (Table.rle 4) (build d.log d.weights) (Table.rle 0)
  let payload ← Seq.encodePayload ts [⟨4,1,3⟩,⟨4,2,3⟩]
  let content := [64,65,66,67,68,69,70,71,72,2,100,4] ++ d.bytes ++ [0] ++ payload
  let head : Block := ⟨true,2,content.length,content⟩
  return (plainHeader.bytes ++ head.bytes,[65,66,67,68,68,68,68,69,70,71,72,69,70,71])

def vectors (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  IO.println "name,position,wireBytes,outputBytes"
  let save (name : String) (id : Nat) (word expected : Bytes) := do
    let k := expected.length
    unless Zstd.decode http k word == some expected &&
        Incremental.file http k (word.map fun b => [b]) == some expected &&
        Zstd.decode http (k-1) word == none && Zstd.decode http k word.dropLast == none do
      throw <| IO.userError s!"frame {name}"
    IO.FS.writeBinFile (dir / (name++".zst")) ⟨word.toArray⟩
    IO.FS.writeBinFile (dir / (name++".bin")) ⟨expected.toArray⟩
    IO.println s!"{name},{id},{word.length},{k}"
  for b in [2,3,4,5,6,32,256,2049] do
    save s!"budget-{b}" (Wide.rareID b) (Wide.wire b) Wide.source
  for i in [28,29,30,31,32,33,40,255,256,1024] do
    let desc : Description := ⟨5,31::(List.replicate (i-1) 0++[-1])⟩
    let bytes := desc.bytes
    let some (t,r) := Seq.readColumn Seq.ofc none 2 (bytes++[1,2,3]) | throw <| IO.userError "table"
    let legacy := Seq.readColumn (Seq.ofThrough 31) none 2 (bytes++[1,2,3])
    unless t.cells[31]!.symbol == i && t.cells.size == 32 && r == [1,2,3] &&
        (legacy.isSome == decide (i ≤ 31)) do throw <| IO.userError "ceiling"
    save s!"one-{i}" i (custom bytes) Wide.source
    let some (wire,output) := two i | throw <| IO.userError "two labels"
    save s!"two-{i}" i wire output
  for i in [:256] do
    let some (t,r) := Seq.readColumn Seq.ofc none 1 [UInt8.ofNat i,173]
      | throw <| IO.userError "RLE"
    unless t.cells[0]!.symbol == i && r == [173] do throw <| IO.userError "RLE suffix"

def maximum (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  let wire := Wide.wire 131068
  unless wire.length == 131098 do throw <| IO.userError "maximum"
  IO.FS.writeBinFile (dir / "maximum.zst") ⟨wire.toArray⟩
  IO.FS.writeBinFile (dir / "maximum.bin") ⟨Wide.source.toArray⟩
  IO.println s!"{wire.length} bytes, highest symbol {Wide.rareID 131068}"
  (← IO.getStdout).flush
  unless Zstd.decode http 10 wire == some Wide.source do throw <| IO.userError "maximum output"
  IO.println "maximum decoded"

end SpanStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => SpanStudy.tight
  | ["--vectors",dir] => SpanStudy.vectors dir
  | ["--maximum",dir] => SpanStudy.maximum dir
  | _ => throw <| IO.userError "SpanStudy --oracle | --vectors DIR | --maximum DIR"
