import RCompress.Formats.Zstd.HeaderMenu
import RCompress.Formats.Zstd.WireNeed

open RCompress Zstd Retarget
namespace ZHeaderStudy

abbrev Point := Nat × Nat

def key (h : RawHeader) : Point := (h.bytes.length,h.meaning.window)

def le (a b : Point) := a.1 ≤ b.1 && a.2 ≤ b.2

def insert (xs : List Point) (y : Point) :=
  if xs.any (le · y) then xs else y :: xs.filter (fun x => !le y x)

def bit : Form → Nat
  | .unknown => 1
  | .counted => 2
  | .segment => 4

def allow (i : Nat) : Forms := fun f => i &&& bit f != 0

/-- Visit all descriptor bytes, and every possible window field
    at a compatible descriptor. The raw ID and FCS are then fixed
    by the requested meaning. -/
def brute (q : Request) : IO (Nat × Array (List Point)) := do
  let mut count := 0
  let mut sets := Array.replicate 8 []
  for n in [:256] do
    let some d := Descriptor.read n | continue
    if d.checksum != q.checksum then continue
    let kind := if d.single then Form.segment else if d.sizeBytes == 0 then .unknown else .counted
    let sz := if d.sizeBytes == 0 then 0 else if d.sizeBytes == 2 then q.count-256 else q.count
    if sz ≥ 2^(8*d.sizeBytes) || q.dict ≥ 2^(8*d.dictBytes) then continue
    for wd in [:2^(8*d.windowBytes)] do
      let raw := RawHeader.mk d wd q.dict sz
      let h := raw.meaning
      if h.content.isSome && h.content != some q.count then continue
      if h.window < q.need || q.cap < h.window then continue
      count := count+1
      let point := key raw
      for mask in [:8] do
        if allow mask kind then sets := sets.modify mask (fun xs => insert xs point)
  return (count,sets)

def requests : List Request := Id.run do
  let mut out := #[]
  let ids := #[0,1,255,256,65535,65536,2^32-1,2^32]
  for n in [0,1,255,256,257,1024,65791,65792,131072,8388608,8388609,2^32-1,2^32,
      2^64-1,2^64] do
    for i in [:ids.size] do
      let w := [0,n,1,n+1,1024,n/2,8388608,n][i]!
      let cap := [0,1023,1024,131072,8388608,2^64,2^64,2^64][i]!
      out := out.push ⟨w,cap,n,ids[i]!,i%2 == 0⟩
      out := out.push ⟨min n 131072,2^64,n,ids[i]!,i%2 == 1⟩
  return out.toList

def sweep : IO Unit := do
  let mut comparisons := 0
  let mut valid := 0
  let mut trials := 0
  let mut counts := #[0,0,0]
  for q in requests do
    let (k,sets) ← brute q
    valid := valid+k
    for mask in [:8] do
      comparisons := comparisons+1
      let xs := frontier q (allow mask)
      let ys := sets[mask]!
      unless xs.length ≤ 2 && xs.all (fun r => ys.contains (key r)) &&
          ys.all (fun c => (xs.map key).contains c) do
        throw <| IO.userError s!"frontier {repr q} {mask}"
      counts := counts.modify ys.length (· + 1)
      for h in xs do
        trials := trials+1
        unless !h.desc.unused && readHeader (h.bytes ++ [2,3]) == some (h.meaning,[2,3]) do
          throw <| IO.userError "header"
  IO.println s!"{requests.length} requests, {valid} compatible headers, {comparisons} frontiers, {trials} reads, counts {counts}"

def corpus (file : String) : IO Unit := do
  let name := (System.FilePath.mk file).fileName.getD file
  for mode in ["1","3","9","19","group-priced-4096-16"] do
    let wire := (← IO.FS.readBinFile (file ++ "." ++ mode ++ ".zst")).toList
    let some (.standard h bs _,[]) := readFrame wire | throw <| IO.userError "frame"
    let some (_,rest) := readHeader wire | throw <| IO.userError "header"
    let some report := Projection.scan noTracks 0 bs | throw <| IO.userError "scan"
    let q := Request.mk report.need.both httpMax report.count h.dictionary h.checksum
    for (label,opts) in [("preserve",preserve h.content),("any",anyForm),
        ("counted",preserve (some report.count))] do
      let offers := frontier q opts
      if offers.isEmpty then throw <| IO.userError "no offer"
      for r in offers do
        let kind := if r.desc.single then "segment" else if r.meaning.content.isSome then "counted" else "unknown"
        IO.println s!"{name},{mode},{q.need},{h.window},{wire.length-rest.length},{label},{offers.length},{kind},{r.meaning.window},{r.bytes.length}"

end ZHeaderStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then return ← ZHeaderStudy.sweep
  IO.println "name,mode,need,source_window,source_bytes,policy,points,form,window,bytes"
  for arg in args do ZHeaderStudy.corpus arg
