import RCompress.Formats.Shared.Search.Trade.StandardCharges

namespace Experiments.MARealStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let d := s.dict
  let js := jobs d.transforms
  let fs := families js
  IO.println "base,population,workload,requests,setup,queries,reservedBits,active,projectedFamilies"
  for n in [4:25] do
    let b := Shared.Search.band d n
    let some early := d.get n 0 | throw <| IO.userError "first"
    let some late := d.get n (d.capacity n-1) | throw <| IO.userError "last"
    let all := ((List.range d.transforms.size).filterMap fun i =>
      d.get n (i*b.size)).filter (fun x => !x.isEmpty)
    let sets := [("first",[early]),("last",List.replicate 16 late),
      ("mixed",all),("sameLengthMiss",[List.replicate n 255]),("oversize",[List.replicate 542 65])]
    for (label,xs) in sets do
      let ps := bankCurve d n xs
      let result := ps.map Point.bill
      unless !ps.isEmpty && result.eraseDups.length == ps.length do
        throw <| IO.userError "frontier"
      for p in ps do
        let sel := restore p
        let enabled := fs.filter fun f => f.extent n > 0 && Share.active sel (members js f)
        unless measure (model b.size n xs) js sel == p.bill &&
            result.all (fun c => !decide (c.Fits p.bill) || c == p.bill) do
          throw <| IO.userError "recover"
        let tags := fs.zipIdx.filterMap fun (f,i) =>
          if enabled.contains f then some (toString i) else none
        let path := if tags.isEmpty then "-" else String.intercalate "+" tags
        IO.println s!"{n},{b.size},{label},{xs.length},{p.bill.setup},{p.bill.work},{p.bill.bits},{enabled.length},{path}"

end Experiments.MARealStudy
