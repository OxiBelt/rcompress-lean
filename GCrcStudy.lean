import RCompress.Formats.Gzip.HeaderCRCState

open RCompress Gzip Gzip.Resume
namespace GCrcStudy

def message (p : Point) (more : Bool) :=
  p.fill ++ (if more then [97,98,99,0] else [97,0]) ++ (if p.comment then [67,0] else [])

def file (p : Point) (data : Bytes) :=
  p.opening ++ data ++ CRC.Header.field (CRC.run p.state data) ++ [3,0] ++ List.replicate 8 0

def vector (dir : System.FilePath) (p : Point) : IO Unit := do
  let a := message p false
  let b := message p true
  let tag (xs : Bytes) := CRC.Header.tag (CRC.run p.state xs)
  unless CRC.run CRC.init p.opening == p.state &&
      CRC.Header.resolve a b (tag a) (tag b) == p.state do
    throw <| IO.userError "header state"
  let id := s!"{p.n.val}-{p.comment}-{p.state.toNat}"
  for xs in [a,b] do
    let wire := file p xs
    let some (h,_) := readHeader wire | throw <| IO.userError "header"
    let some (f,[]) := readSubfield h.extra | throw <| IO.userError "subfield"
    unless f.bytes == h.extra && decode 0 wire == some [] do throw <| IO.userError "member"
    IO.FS.writeBinFile (dir / s!"{id}-{xs.length}.gz") ⟨wire.toArray⟩
  IO.println s!"{p.n.val},{p.comment},{p.state.toNat},{p.extent},{p.opening.length},{tag a},{tag b}"

def collisions : IO Unit := do
  IO.println "gap,states,distinct"
  for k in [:3] do
    let mut seen : Std.HashSet (Nat × Nat) := {}
    for i in [:65536] do
      let x := BitVec.ofNat 32 (i*65536)
      let one := CRC.Header.tag x
      let two := CRC.Header.tag (CRC.run x (List.replicate k 1))
      seen := seen.insert (one,two)
    unless seen.size == 2^(8*k) do throw <| IO.userError "projection"
    IO.println s!"{k},65536,{seen.size}"

end GCrcStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then return ← GCrcStudy.collisions
  let [dir] := args | throw <| IO.userError "output directory"
  IO.FS.createDirAll dir
  IO.println "remaining,comment,state,xlen,prefix,first,second"
  for n in [0,1,2,3,4,127,255,256,4096,65531,65532,65535] do
    for comment in [false,true] do
      for state in [0,0xffffffff,0x12345678] do
        GCrcStudy.vector dir ⟨⟨n%65536,Nat.mod_lt _ (by decide)⟩,comment,state⟩
