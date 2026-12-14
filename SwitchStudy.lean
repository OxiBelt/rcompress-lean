import RCompress.Experiments.StrictEnvelope
import RCompress.Cost.SwitchLimit

open RCompress Wire Brotli SwitchRule

namespace SwitchStudy

/-- Numerical type interpretation independent of nextType, for
    a one-symbol type code and a count with two extra bits. -/
def assign (n prev now tag : Nat) :=
  match tag with
  | 0 => prev
  | 1 => if now+1 == n then 0 else now+1
  | k+2 => k

def observe (x : Option (Category × Bits)) :=
  x.map fun (s,r) => (s.current,s.previous,s.remaining,s.seen,r)

def check (n : Nat) : IO Unit := do
  let mut tests := 0
  let mut repeats := 0
  for now in [:n] do
    for tag in [:n+2] do
      let prev := if now == 0 then n-1 else now-1
      let sw := Switches.mk (.single tag) (.single 0)
      let src : Category :=
        {size := n, codes := some sw, previous := prev, current := now, seen := [now]}
      let more := [true,false]
      let bs := [false,true] ++ more
      let v := assign n prev now tag
      let old := observe (src.request.run bs)
      let alternate := observe ((early src).run bs)
      let want := if v == now then none else some (v,now,2,[v,now],more)
      unless old == want && alternate == want do throw <| IO.userError "switch"
      tests := tests+1
      if want.isNone then repeats := repeats+1
  IO.println s!"{n},{tests},{repeats}"

def examples (dir : System.FilePath) : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.FS.createDirAll dir
  IO.println "name,bytes,accepted"
  for lane in SwitchRule.examples do
    for i in [false,true] do
      for j in [false,true] do
        let src := wire lane i j
        let name := stream lane i j
        let out := decompress std 9 src
        let good := i && !j
        unless out == (if good then some (List.replicate 9 65) else none) do
          throw <| IO.userError name
        IO.FS.writeBinFile (dir / (name ++ ".br")) ⟨src.toArray⟩
        IO.println s!"{name},{src.length},{good}"
  IO.FS.writeBinFile (dir / "expected.bin") (ByteArray.mk (Array.replicate 9 65))

end SwitchStudy

def main (args : List String) : IO Unit := do
  if let [dir] := args then return ← SwitchStudy.examples dir
  IO.println "types,queries,repeated"
  for n in [2:257] do SwitchStudy.check n
