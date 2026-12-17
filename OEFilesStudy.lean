import RCompress.Formats.Shared.One
import RCompress.Algorithms.Reservation.CanterburyPlans
import RCompress.Experiments.Archive
import RCompress.Formats.Container.Rolling.ExternalChannels

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

namespace ChannelFiles

def header := "file,mode,input,output,cut,archive,grant,claim,committed,used,queued,resident,live,savedPrefix,savedOverlap,reads,rotated"

def build (xs : Bytes) (n cut first mid : Nat) (dict : Bytes) :=
  let wire := if dict.isEmpty then Container.Codec.br first
    else .shared first [⟨false,.resource 5⟩]
  let body := [Experiments.Box.data .first (xs.take cut) wire,.padding 0,
    Experiments.Box.data .middle [] (.keep mid),
    Experiments.Box.data .last (xs.drop cut) (.keep (n-first-mid))]
  if dict.isEmpty then Container.Frame.put 0 body
  else Container.Builder.emit {} (Experiments.Box.data .whole dict .raw
    Experiments.Box.hiddenFlags :: body)

def compare (s : Brotli.Standard) (file : String) (plain wire dict : Bytes) : IO Unit := do
  let n := plain.length
  let cut := if dict.isEmpty then (wire.length+1)/2 else wire.length
  let source := {Brotli.ordinary s with lz := dict.toArray}
  let f := Brotli.Growth.begin ⟨.minimax,n⟩ s.context source (!dict.isEmpty)
  let prefixRun := Brotli.Growth.Study.receive f (wire.take cut)
  let produced := prefixRun.state.stored.size
  let available := (Brotli.Growth.Trim.drain prefixRun).state.stored.tape.base.used
  if dict.isEmpty then
    unless prefixRun.state.window == 1008 do throw <| IO.userError "advertised window"
  for (tag,claim) in [("current",produced),("window",produced-available),("deferred",0)] do
    let middle := (produced-claim)/2
    let encoded := build wire n cut claim middle dict
    let some frame := Container.Frame.parse encoded | throw <| IO.userError "syntax"
    let k := n+dict.length
    let parts := Brotli.Growth.Study.packets 509 encoded
    let some (x,0) := Container.Rolling.decode .minimax {} s k encoded.length parts |
      throw <| IO.userError s!"scheduled {file} {tag}"
    let some (y,0) := Container.Stream.Extraction.decode {} s k encoded.length [encoded] |
      throw <| IO.userError s!"reference {file} {tag}"
    unless x == y && x.visible == [plain] do throw <| IO.userError "resource bytes"
    let previous := if dict.isEmpty then 1 else 2
    let some (live,credit) := (frame.entries.take previous).foldlM (step .minimax {} s) ({},k) |
      throw <| IO.userError "first data"
    let some z := live.running | throw <| IO.userError "stopped early"
    let a := z.reader
    let span := a.held+a.used
    let overhead := min a.used (produced-claim)
    let reclaimed := min claim (produced-a.used)
    unless a.flow.state.stored.size == produced && a.used == available &&
        a.claimed == claim && a.held ≤ credit && span+reclaimed == produced &&
        span+overhead == a.used+(produced-claim) && a.resident ≤ 2*a.used do
      throw <| IO.userError "retention"
    let some (last,reads,turns) := audit .minimax {} s ({},k) frame.entries |
      throw <| IO.userError "meter"
    unless deliver last == some (x,0) && turns ≤ reads && reads ≤ k do
      throw <| IO.userError "invoice"
    IO.println s!"{file},{tag},{wire.length},{n},{cut},{encoded.length},{k},{claim},{produced},{a.used},{a.held},{a.resident},{span},{reclaimed},{overhead},{reads},{turns}"
    (← IO.getStdout).flush

def controls (s : Brotli.Standard) : IO Unit := do
  for n in [1008,1009,4096,65537] do
    let a := (List.range n).map fun i => UInt8.ofNat (i*11+1)
    let b := List.replicate (n+64) (207 : UInt8)
    let wire := (Brotli.Growth.Trim.sample ⟨10,false⟩ a b).flatten
    compare s s!"raw-{n}" (a++b) wire []
  let dict : Bytes := [65,66,67,68]
  let wire := Shared.One.emit 4096 4 4096
  let output := (List.range 4096).map fun i => UInt8.ofNat (65+i%4)
  compare s "prefix" output wire dict

def file (s : Brotli.Standard) (directory path : String) : IO Unit := do
  let name := (System.FilePath.mk path).fileName.getD path
  let raw := (← IO.FS.readBinFile path).data.toList
  let input := (← IO.FS.readBinFile (System.FilePath.mk directory / (name++".br"))).data.toList
  compare s name raw input []
  let seed := raw.take 2048
  let encoded := (← IO.FS.readBinFile ((path.dropEnd 4).toString ++ ".head.dict.br")).data.toList
  compare s (name++".shared") seed encoded seed

end ChannelFiles

def main (args : List String) : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "standard"
  IO.println ChannelFiles.header
  match args with
  | [] => ChannelFiles.controls std
  | dir::files => for path in files do ChannelFiles.file std dir path
