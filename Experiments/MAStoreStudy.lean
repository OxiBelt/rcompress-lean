import RCompress.Formats.Shared.Search.Trade.ResidentTables

namespace Experiments.MAStoreStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

open Shared.Search.Trade.Frozen

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w : Words := ⟨1::List.replicate 27 0,[0,0,0,0,65,65,65,65]⟩
  let r : Recipes := ⟨[],[⟨0,0,22⟩,⟨0,0,22⟩],[0,1]⟩
  let xs : List Bytes := [[0,0,0,0],[65,65,65,65],[66,66,66,66],[255]]
  IO.println "bindings,cap,rows,total,actualLimit,worstLimit,queries,success"
  for k in [1,2,8,16,64] do
    let f : Shared.File := ⟨[],[w],[r],List.replicate k ⟨0,0⟩,none⟩
    let some g := Shared.File.read false f.put | throw <| IO.userError "parse"
    let ref := Share.index (Share.static .scan) s g
    for cap in [0,135,136,175,1024] do
      let resident := Frozen.store xs cap (preference 0 1) s g
      let view := resident.view
      let mut ok := 0
      unless resident.rows.length == 28*k && resident.account ≤ resident.rows.length*cap &&
        resident.account ≤ 1792*cap do throw <| IO.userError "capacity"
      for x in xs do
        let value := view.write x
        unless value == ref.write x do throw <| IO.userError "reused"
        if value.isSome then ok := ok+1
      IO.println s!"{k},{cap},{resident.rows.length},{resident.account},{resident.rows.length*cap},{1792*cap},{xs.length},{ok}"

end Experiments.MAStoreStudy
