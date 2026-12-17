import RCompress.Formats.Shared.Search.Trade.AllProjections

namespace Experiments.MAAllStudy

open RCompress Brotli Shared Shared.Search Shared.Search.Share Shared.Search.Trade

def run : IO Unit := do
  IO.println "classes,families,raw,expanded,retained,minTrace,maxTrace"
  let rate : Tariffs := fun f => ⟨if f == .moving true then ⟨8,0,512⟩ else ⟨16,0,1024⟩,
    fun j m => match m with
      | .scan => ⟨0,j.rows.length*8,0⟩
      | .post => ⟨4*j.rows.length,8,25*(slots j.rows.length)⟩
      | .project => ⟨0,j.rows.length,0⟩⟩
  for g in [1,2,3,4] do
    for n in [:8] do
      let fs : List Family := [.moving true,.moving false,.fixed .identity,.fixed (.all .ferment)]
      let js := (List.range n).map fun i =>
        Job.mk ⟨[UInt8.ofNat i],fs[i%g]?.getD (.moving false),[]⟩ (consecutive (i+1))
      let space := program rate js
      let all := space.expand
      let front := space.solve
      let sizes := front.map (fun p => p.route.length)
      unless all.all (fun p =>
        let visited := p.route.map Prod.fst
        visited.length == n && js.all visited.contains &&
          front.any (fun q => decide (q.bill.Fits p.bill))) do
        throw <| IO.userError "trace"
      IO.println s!"{n},{(families js).length},{3^n},{all.length},{front.length},{sizes.min?.getD 0},{sizes.max?.getD 0}"

end Experiments.MAAllStudy
