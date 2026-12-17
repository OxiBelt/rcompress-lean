import RCompress.Formats.Shared.Search.Share.CrossFamily

namespace Experiments.LZAllStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

open Shared.Search.Share.Pricing

def run : IO Unit := do
  let jobs := (List.range 7).map fun i =>
    Job.mk ⟨[UInt8.ofNat i],.moving (i%2 == 0),[]⟩ [(0,i)]
  let decode := fun k j =>
    let n := ((j : Job).shape.lead.headD 0).toNat
    match (k : Nat) / 3^n % 3 with
    | 0 => Share.Path.scan
    | 1 => .post
    | _ => .project
  IO.println "model,assignments,minimum,matching,opened"
  for r in [:24] do
    let ps : Prices := fun f => ⟨if f == .moving true then r else 30-r,
      fun j p =>
        let i := (j.shape.lead.headD 0).toNat
        match p with
        | .scan => (2*i+5*r)%33
        | .post => (3*i+r)%37
        | .project => (i+r)%13⟩
    let independent := fun (sel : Selection) =>
      let visits := fee (fun j => (ps j.shape.family).bill j (sel j)) jobs
      let indexes := (jobs.filter (fun j => sel j == .project)).map (fun j => j.shape.family)
      visits + (indexes.eraseDups.map fun f => (ps f).setup).sum
    let totals := (List.range (3^7)).map fun k => independent (decode k)
    let chosen := schedule ps jobs
    let result := quote ps jobs chosen
    unless totals.min? == some result && independent chosen == result do
      throw <| IO.userError "family choices"
    IO.println s!"{r},{totals.length},{result},{totals.count result},{(chosenFamilies ps jobs).length}"

end Experiments.LZAllStudy
