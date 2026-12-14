import RCompress.Cost.ZstdJumpExamples
import RCompress.Formats.Zstd.MoveFrame

open RCompress SeriesCost Zstd Retarget Archive

namespace ZSeriesStudy

def schedules : List Task → List Bill
  | [] => [⟨0,0⟩]
  | t::ts =>
    let rest := schedules ts
    t.options.flatMap fun r => rest.map fun b =>
      Bill.mk (r.bytes.length+b.bytes) (max r.meaning.window b.peak)

def face (ts : List Task) :=
  let all := schedules ts
  all.eraseDups.filter fun a => !all.any fun b =>
    a != b && b.bytes ≤ a.bytes && b.peak ≤ a.peak

def equal (a b : List Bill) := a.length == b.length && a.all (fun x => b.contains x)

def commonRows : List Task := flexible ++
  [⟨⟨0,httpMax,0,0,true⟩,anyForm⟩,
   ⟨⟨1,httpMax,1024,12,false⟩,anyForm⟩,
   ⟨⟨8193,httpMax,8500,65536,false⟩,anyForm⟩,
   ⟨⟨8193,httpMax,9215,256,false⟩,anyForm⟩,
   ⟨⟨1,100,4096,12,false⟩,anyForm⟩,
   ⟨⟨100,httpMax,640,12,true⟩,noSegment (preserve (some 640))⟩]

def variants : List Task := (commonRows.take 4) ++
  [mandatory 1025,mandatory 1026,mandatory 1050,mandatory 1151]

def check (name : String) (palette : List Task) (sync : Bool) : IO Unit := do
  let mut instances := [[]]
  for n in [:5] do
    let mut hits := 0
    let mut missed := 0
    let mut maxSize := 0
    let mut examined := 0
    let mut fast := 0
    for ts in instances do
      let oracle := face ts
      let shared := ts.all Task.shared
      if shared then fast := fast+1
      let selected := synchronize ts
      unless equal selected oracle do throw <| IO.userError "frontier"
      if sync && (!shared || selected.length > 2) then throw <| IO.userError "dispatch"
      let two := pair fee rounded (ts.map Task.options)
      if !equal two oracle then missed := missed+1
      hits := hits+oracle.length
      examined := examined+(ts.map fun t => t.options.length).foldl (· * ·) 1
      maxSize := max maxSize selected.length
    IO.println s!"{name},{n},{instances.length},{examined},{hits},{maxSize},{fast},{missed}"
    if n < 4 then instances := palette.flatMap fun t => instances.map (t :: ·)

def corpus (files : List String) : IO Unit := do
  IO.println "level,policy,members,alternatives,short_path,points,header_bytes,peak"
  for mode in ["1","3","9","19","group-priced-4096-16"] do
    let mut packets := #[]
    for file in files do
      let wire := (← IO.FS.readBinFile (file ++ "." ++ mode ++ ".zst")).toList
      let some a := trusted http ⟨httpMax,none⟩ wire | throw <| IO.userError "checked fixture"
      packets := packets.push a
    for kind in ["preserve","optional","declare","grid"] do
      let ts := packets.toList.map fun a =>
        let enable := match kind with
          | "preserve" => preserve a.original.content
          | "optional" => anyForm
          | "declare" => preserve (some a.request.count)
          | _ => noSegment (preserve a.original.content)
        Task.mk a.request enable
      let options := ts.map Task.options
      let frontier := synchronize ts
      unless equal frontier (face ts) do throw <| IO.userError "corpus frontier"
      let total := (options.map List.length).foldl (· * ·) 1
      for bill in frontier do
        let some headers := schedule fee bill.peak options | throw <| IO.userError "witness"
        unless SeriesCost.bill fee headers == bill do throw <| IO.userError "bill"
        IO.println s!"{mode},{kind},{ts.length},{total},{ts.all Task.shared},{frontier.length},{bill.bytes},{bill.peak}"

end ZSeriesStudy

def main (args : List String) : IO Unit := do
  if !args.isEmpty then return ← ZSeriesStudy.corpus args
  IO.println "group,frames,instances,plans,points,max_points,short_path,unguarded_misses"
  ZSeriesStudy.check "common" ZSeriesStudy.commonRows true
  ZSeriesStudy.check "mixed" ZSeriesStudy.variants false
