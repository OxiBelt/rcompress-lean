import RCompress.Formats.Deflate.PadWire
import RCompress.Formats.Gzip.Member

open RCompress Wire LZ Deflate Splice

namespace KeepStudy

/-- Compare actual filler bits, including every possible gap in
    a first stored block. No use of the selector's tag predicates. -/
def trials (p : Nat) : List (List Piece) :=
  let fixed := (List.range 5).map (fun n => List.replicate n Align.ten)
  let stored := (List.range (2^padding (p+3))).map fun i =>
    [Piece.stored (low (padding (p+3)) i) []]
  let wide := (List.finRange 16).flatMap fun v =>
    (List.finRange 8).map fun e => [Filler.block v e]
  fixed ++ stored ++ wide ++ (fixed.map (· ++ [Align.raw]))

def oracle (p cap : Nat) (h : Bits) (plans : List (Nat × Bits)) :=
  plans.foldl (fun best pair =>
    let bs := pair.2
    if pair.1 ≤ cap && (p+bs.length)%8 == 0 && bs.take h.length == h then
      Nat.min best bs.length else best) 1000

def patches (a b : Bytes) :=
  (a.zip b).countP fun z => z.1 != z.2

def persist (dir : System.FilePath) (key : String) (msg out : Bytes) := do
  IO.FS.writeBinFile (dir / (key++".bin")) ⟨msg.toArray⟩
  IO.FS.writeBinFile (dir / (key++".gz")) ⟨(Gzip.wrap {} msg out).toArray⟩

def short (dir : System.FilePath) : IO Unit := do
  let mut attempts := 0
  let mut allowed := Array.replicate 5 0
  let mut methods := Array.replicate 4 0
  for p in [:8] do
    let i := (p+6)%8
    let msg := List.replicate i (255 : UInt8)
    let first := fixedBlock true (msg.map Token.lit)
    let last := (pack (fixedBlock true [.lit 42])).modify 2 (fun b => b ||| 252)
    let plans := (trials p).map fun xs => (xs.length,Align.before p xs)
    for h in Pad.patterns p do
      let left := pack (first++h)
      for cap in [:5] do
        let best := oracle p cap h plans
        let method := Pad.pick first.length cap h
        let pair := Pad.link 32768 0 (i+1) cap left last
        attempts := attempts+plans.length
        unless ((method.map (Pad.charge first.length)).getD 1000) == best &&
            pair.isSome == method.isSome do throw <| IO.userError s!"oracle {p}/{cap}/{value h}"
        if let some wire := pair then
          allowed := allowed.modify cap (·+1)
          unless wire.take left.length == left.modify 0 (· - 1) &&
              wire.drop (wire.length-last.length) == last &&
              inflate (i+1) wire == some (msg++[42]) &&
              wire.length ≤ left.length+last.length+11 do
            throw <| IO.userError "recovery"
          if cap == 3 then
            let some chosen := method | throw <| IO.userError "pick"
            let idx := match chosen with
              | .plain => 0
              | .raw => 1
              | .fixed _ => 2
              | .tree => 3
            methods := methods.modify idx (·+1)
            persist dir s!"{p}-{value h}" (msg++[42]) wire
  IO.println s!"{attempts} candidate checks, admitted {allowed}, methods {methods}"

def read (f : String) : IO Bytes := do return (← IO.FS.readBinFile f).toList

def report (dir : System.FilePath) (xs : List String) : IO Unit := do
  IO.println "left,phase,pad,raw_left,raw_right,aligned,preserved,changes"
  for (l,r) in xs.zip (xs.rotateLeft 1) do
    let a ← read (l++".6.raw")
    let b ← read (r++".6.raw")
    let name := (System.FilePath.mk l).fileName.getD "missing"
    let msg := (← read l) ++ (← read r)
    let some (ps,_) := rawRead .complete 32768 0 msg.length a |
      throw <| IO.userError "raw"
    let p := Align.position ps
    let hint := Pad.trailing a ps
    let some aligned := Align.link .complete 32768 0 msg.length 3 a b |
      throw <| IO.userError "aligned"
    let result := Pad.link 32768 0 msg.length 3 a b
    let held := s!"{name},{p%8},{value hint},{a.length},{b.length},{aligned.length}"
    match result with
    | none => IO.println s!"{held},NA,NA"
    | some out =>
      let changed := patches a out
      unless changed == 1 && out.drop (out.length-b.length) == b &&
          out.length ≥ aligned.length do throw <| IO.userError "bytes"
      persist dir name msg out
      IO.println s!"{held},{out.length},{changed}"

end KeepStudy

def main (args : List String) : IO Unit := do
  let dir::paths := args | throw <| IO.userError "KeepStudy DIR [FILE...]"
  IO.FS.createDirAll dir
  if paths.isEmpty then KeepStudy.short dir else KeepStudy.report dir paths
