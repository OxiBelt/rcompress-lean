import RCompress.Experiments.GrowthFamily
import RCompress.Cost.PhaseClasses
import Std.Data.HashSet.Basic

open RCompress Wire Brotli Bridge PhaseMap
namespace BPriceStudy

/-- The oracle inserts all linear lengths and every pair of bit
    runs separated by a forced alignment. Deduplicate by observations. -/
def census (n : Nat) : IO Unit := do
  let mut keys : Std.HashSet (List Nat) := {}
  let mut closed : Std.HashSet (List Nat) := {}
  let mut inputs := 0
  for left in [:n+1] do
    let linear := [Effect.linear left]
    for right in [:n+2] do
      let xs := if right > n then linear else
        [Effect.linear left,alignAt 0 0,Effect.linear right]
      let oracle := (List.range 8).map fun pos =>
        if right > n then pos+left else
        let q := pos+left
        q + padding q + right
      if oracle.headD 0 ≤ n then
        let a := parallel xs
        let idx := rank n a
        unless (List.range 8).map a.eval == oracle && unrank n idx == a && idx < cap n &&
            (List.range 8).map (fun p => (p+a.key+7)/8) == oracle.map octets do
          throw <| IO.userError "effect"
        keys := keys.insert oracle
        closed := closed.insert (oracle.map octets)
        inputs := inputs+1
  unless keys.size == cap n do throw <| IO.userError "count"
  IO.println s!"{n},{inputs},{keys.size},{closed.size}"

def checkFamily (t : ContextTables) (d : Sources) (dir : System.FilePath) (n : Nat) : IO Unit := do
  let rs := Extreme.family n
  let before := Extreme.streams false n
  let after := Extreme.streams true n
  let k := n*50640
  unless convert t d false true k ⟨16,true⟩ before == some after &&
      convert t d true false k ⟨16,false⟩ after == some before &&
      after.length == before.length+2+256*n do throw <| IO.userError "conversion"
  for b in [false,true] do
    let file := if b then after else before
    let value := parallel (rs.map (Row.effect b))
    unless quoteBytes ⟨16,b⟩ rs == file.length && value.key == suffixPrice b rs &&
        decode t d b k file == some (List.replicate k 0) do throw <| IO.userError "quote"
    IO.FS.writeBinFile (dir / s!"{n}-{b}.br") ⟨file.toArray⟩
  IO.FS.writeBinFile (dir / s!"{n}.bin") (ByteArray.mk (Array.replicate k 0))
  IO.println s!"{n},{k},{before.length},{after.length},{depth rs.length},{work (depth rs.length) rs.length}"

end BPriceStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    IO.println "limit,wires,maps,terminal"
    for n in [:129] do
      BPriceStudy.census n
    return
  let [dir] := args | throw <| IO.userError "output directory"
  let some std := Brotli.standard | throw <| IO.userError "standard"
  IO.FS.createDirAll dir
  IO.println "coded,output,before,after,depth,pairs"
  for n in [0,1,2,3,4,7] do
    BPriceStudy.checkFamily std.context (Brotli.ordinary std) dir n
