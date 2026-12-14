import RCompress.Experiments.RealSchedule

open RCompress Wire Brotli Common Shared
namespace BGroupRealStudy
open Group.Real

def run (s : Standard) (id : String) (d : Nat) (xs : List Group.Input)
    (a z : List Nat) : IO Unit := do
  let dict := (files d).put
  let some batch := Group.plan s false dict xs | throw <| IO.userError "input"
  unless batch.front .concurrent == a && batch.front .sequential == z do
    throw <| IO.userError "menu"
  for c in a do
    let some out := Group.rewrite s false dict xs .concurrent 3 c
      | throw <| IO.userError "concurrent"
    let other := Group.rewrite s false dict xs .sequential 5 c
    unless other == (if z.contains c then some out else none) &&
        out.files.map (Group.evaluate s false out.dictionary) ==
          batch.records.map (fun r => some r.decoded) do throw <| IO.userError "decoded"
    let costs := price batch.clients
    let suffix := d-c
    IO.println s!"{id},{d},{c},{suffix},{costs .concurrent c},{costs .sequential c},{z.contains c}"

end BGroupRealStudy

open Group.Real in
def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "standard"
  IO.println "group,seed,cut,suffix,sum,peak,sequential"
  BGroupRealStudy.run std "endpoint" 2048 (joint 2048 2048) [0,2048] [0,2048]
  BGroupRealStudy.run std "incompatible" 3072 (joint 3072 3073) [0] [0]
  BGroupRealStudy.run std "scheduling" 4096 competing [0,1024,3072,4096] [4096]
