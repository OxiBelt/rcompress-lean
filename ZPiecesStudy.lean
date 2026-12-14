import RCompress.Cost.SeriesFuel

open RCompress Zstd Retarget Archive

namespace ZPiecesStudy

def skip (tag : Nat) (bytes : Bytes) :=
  Wire.little 4 (0x184d2a50 + tag) ++ Wire.little 4 bytes.length ++ bytes

def checkedRun : Bytes :=
  let header := { plainHeader with desc := { plainHeader.desc with checksum := true } }
  let value := XXH.checksum (List.replicate 42 91)
  header.bytes ++ (Block.mk true 1 42 [91]).bytes ++ Wire.little 4 value

def compare (p : Policy) (xs : Bytes) (k : Nat) : IO Bool := do
  let route := Archive.prepare p ⟨httpMax,none⟩ k xs
  let sum := route.map (fun pieces => (pieces.map Piece.count).sum)
  unless sum == (SplitReplay.decode p k xs).map List.length do
    throw <| IO.userError "credit or acceptance"
  if let some pieces := route then
    unless 8*pieces.length ≤ xs.length && (pieces.map retained).sum ≤ xs.length do
      throw <| IO.userError "size"
  return route.isSome

def grid : IO Unit := do
  let mut attempts := 0
  let mut valid := 0
  for tag in [:16] do
    let one := skip tag ((List.range tag).map Nat.toUInt8)
    let test := one ++ encodePlain [1,2] ++ checkedRun ++ skip (15-tag) [8,0,9] ++ emptyFrame
    for xs in [test,test.set (one.length+24) 0] do
      for i in [:xs.length+1] do
        for k in [0,1,2,43,44,100] do
          for rule in [WindowRule.rfc,.inclusive] do
            if ← compare { http with rule } (xs.take i) k then valid := valid+1
            attempts := attempts+1
  IO.println s!"{attempts} prefix and credit queries, {valid} complete"
  IO.println "frames,bytes,retained,repeated"
  for n in [1,2,3,4,32,128,512,2048] do
    let xs := copies n
    let some pieces := Archive.prepare http ⟨httpMax,none⟩ 0 xs
      | throw <| IO.userError "empty sequence"
    let len := (pieces.map retained).sum
    unless pieces.length == n && len == 3*n do throw <| IO.userError "empty body"
    let before := ((List.range n).map (fun i => 3+9*i)).sum
    IO.println s!"{n},{xs.length},{len},{before}"

def corpus (files : List String) : IO Unit := do
  IO.println "mode,frames,bytes,output,stored,skip,headers"
  for mode in ["1","3","9","19","group-priced-4096-16"] do
    let mut xs := #[]
    let mut count := 0
    let mut metadata := 0
    let mut expected := #[]
    for (path,i) in files.zipIdx do
      let wire := (← IO.FS.readBinFile (path ++ "." ++ mode ++ ".zst")).toList
      let extra := skip (i%16) (wire.take 37)
      let some (_,kept) := separate wire | throw <| IO.userError "single frame"
      xs := xs ++ extra.toArray ++ wire.toArray
      expected := expected.push extra |>.push kept
      metadata := metadata+extra.length
      count := count+(← IO.FS.readBinFile path).size
    let actual := Archive.prepare http ⟨httpMax,none⟩ count xs.toList
    let some entries := actual | throw <| IO.userError "archive"
    let ranges := entries.map fun piece =>
      match piece with
      | .skip bytes => bytes
      | .standard plan => plan.keep
    unless ranges == expected.toList &&
        (entries.map Piece.count).sum == count &&
        (Archive.prepare http ⟨httpMax,none⟩ (count-1) xs.toList).isNone do
      throw <| IO.userError "range or credit"
    let kept := (entries.map retained).sum
    IO.println s!"{mode},{entries.length},{xs.size},{count},{kept},{metadata},{xs.size-kept}"
    (← IO.getStdout).flush

end ZPiecesStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then return ← ZPiecesStudy.grid
  ZPiecesStudy.corpus args
