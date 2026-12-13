import RCompress.Spec.ZstdCauses
import RCompress.Formats.Zstd.HTTPGate
import RCompress.Pipeline.ZstdReportPull

open RCompress Wire Zstd
namespace ReportStudy

def raw (last : Bool) (xs : Bytes) := (Block.mk last 0 xs.length xs).bytes
def compressed (xs : Bytes) := (Block.mk true 2 xs.length xs).bytes
def repeated (last : Bool) (n : Nat) := (Block.mk last 1 n [90]).bytes
def normal := magic ++ [0,0]
def dictionary := magic ++ [1,0,11] ++ raw true []
def repeatedMatch (ll ml off : Nat) (extra : Bits) :=
  [1,84,UInt8.ofNat ll,UInt8.ofNat off,UInt8.ofNat ml] ++ Reverse.finish extra
def far := normal ++ repeated false 1024 ++ compressed ([0] ++ repeatedMatch 0 0 10 (high 10 3))
def badHash := magic ++ [4,0] ++ raw true [90] ++ little 4 0
def badTrailer := normal ++ raw false [90] ++ compressed [0]
def ceiling := normal ++ raw false [90] ++ repeated true 3

structure Case where
  name : String
  k : Nat
  wire : Bytes
  outcome : Report.Fault
  policy : Policy := http

def sample (name : String) (wire : Bytes) (error : Report.Fault) (k := 2048)
    (policy := http) : Case := ⟨name,k,wire,error,policy⟩

def cases : List Case := [
  sample "empty" [] .empty,
  sample "magic" [0,1,2,3] .opening,
  sample "truncated" (magic++[4]) .incompleteHeader,
  sample "skip" (little 4 0x184d2a50 ++ little 4 3 ++ [0,1]) .incompleteHeader,
  sample "next" (normal++raw false [1]) .incompleteBlock,
  sample "tail" badHash.dropLast .incompleteChecksum,
  sample "reserved" (magic++[8]) .opening,
  sample "block" (normal++[7,0,0]) .block,
  sample "window" (HTTP.emptyFrame 105) (.window 9437184 8388608),
  sample "id" dictionary (.missing 11),
  sample "registration" dictionary (.reserved 11) 2048 {http with publicUse := true},
  sample "different" dictionary (.dictionary 11 42) 2048
    {http with dictionary := fun _ => some {emptyDictionary with id := 42}},
  sample "literalhead" (normal++compressed []) .literalHeader,
  sample "four" (normal++compressed (Literals.header 3 6 6 true)) (.literalSize 6 10),
  sample "fresh" (normal++compressed (Literals.header 2 6 11 true)) (.literalSize 11 12),
  sample "tree" (normal++compressed (Literals.header 3 6 10 true)) .literalData,
  sample "sequences" badTrailer .sequences,
  sample "zero" (normal++compressed ([0]++repeatedMatch 0 0 1 [true])) (.offset 3),
  sample "history" (normal++compressed ([0]++repeatedMatch 0 0 0 [])) (.unavailable 4 0),
  sample "atwindow" far (.distance 1024 1024),
  sample "pool" (normal++compressed ([0]++repeatedMatch 2 0 0 [])) (.shortPool 2 0),
  sample "max" (normal++compressed ([8,90]++repeatedMatch 1 52 0 (high 16 0)))
    (.blockLimit 65540 1024),
  sample "credit" ceiling (.output 3 2) 3,
  sample "creditmatch" (normal++compressed ([8,90]++repeatedMatch 1 0 0 [])) (.output 4 3) 3,
  sample "size" (magic++[32,4]++raw true [65,66,67]) (.length 4 3),
  sample "checksum" badHash (.checksum (XXH.checksum [90]) 0)
]

def run (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  IO.println "case,wire,limit,code,splits"
  for c in cases do
    let xs := c.wire
    let check := fun (parts : List Bytes) => do
      let actual := Report.file c.policy c.k parts
      unless (match actual with | .error e => e == c.outcome | _ => false) do
        throw <| IO.userError s!"{c.name} expected {repr c.outcome} got {repr actual}"
    unless (Zstd.decode c.policy c.k xs).isNone do throw <| IO.userError "reference success"
    let mut count := 0
    for i in [:xs.length+1] do
      for j in [i:xs.length+1] do
        check [xs.take i,[],(xs.drop i).take (j-i),[],xs.drop j]
        count := count+1
    check (xs.map (fun x => [x]))
    IO.FS.writeBinFile (dir / (c.name++".zst")) ⟨xs.toArray⟩
    IO.println s!"{c.name},{xs.length},{c.k},{c.outcome.code},{count}"
  let h := {http with rule := WindowRule.inclusive}
  unless (Report.file h 1027 (far.map (fun b => [b]))).toOption == some (List.replicate 1027 90) do
    throw <| IO.userError "inclusive window"
  for p in [{http with dictionary := fun _ => some {emptyDictionary with id := 11}},
      {http with
        publicUse := true
        registered := fun i => i == 11
        dictionary := fun _ => some {emptyDictionary with id := 11}}] do
    unless (Report.file p 0 [dictionary]).toOption == some [] do throw <| IO.userError "ID control"

end ReportStudy

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "ReportStudy DIR"
  ReportStudy.run dir
