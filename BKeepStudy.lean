import RCompress.Formats.Shared.TrimmedPair
import RCompress.Experiments.Shared

open RCompress Wire Brotli Retention Resize
namespace BKeepStudy

def files (s : Standard) (n : Nat) (custom : Bool) : IO Unit := do
  let seed := (List.range n).map fun i => UInt8.ofNat (33+i%90)
  let f : Shared.File := ⟨seed,if custom then Experiments.SharedVectors.custom.tables else {}⟩
  let digits := Varint.put n
  let long := digits.dropLast ++ [digits.getLast?.getD 0 + 128,0]
  for raw in [digits,long] do
    let source := f.writeWith raw
    unless Shared.File.read false source == some f &&
        (Shared.File.cut source (n+1)).isNone do throw <| IO.userError "input"
    for k in [0,1,4,127,128,16383,16384,n].eraseDups do
      if k > n then continue
      let some patch := Shared.File.cut source k | throw <| IO.userError "cut"
      let wire := patch.apply source
      let rebuilt := f.trim k
      unless wire == rebuilt.put && Shared.File.read false wire == some rebuilt &&
          patch.front.length ≤ 11 && wire.length+(n-k) ≤ source.length do
        throw <| IO.userError "tables"
      let mut cases := 0
      if 2 ≤ k then
        for count in [k,k+7] do
          let data := Shared.One.emit count k count
          let out := LZ.periodic seed k count
          unless Shared.decompress s false source count data == some out &&
              Shared.decompress s false wire count data == some out do
            throw <| IO.userError "periodic suffix"
          cases := cases+1
      IO.println s!"{custom},{n},{raw.length},{k},{source.length},{wire.length},{patch.front.length},{patch.skip},{cases}"

def effects (std : Standard) : IO Unit := do
  let src : Sources := {Brotli.ordinary std with lz := #[0,1,2,3,4,5,6,7]}
  IO.println "window,queries,compatible,history,dictionary,crossing,word,word_hit,coincidence"
  for a in [0,1,3,5,8] do
    let e : Environment := ⟨std.context,src,a,false⟩
    let mut stats := Array.replicate 8 0
    for p in [:11] do
      let h : History := {bytes := (List.range p).map Nat.toUInt8 |>.toArray}
      for d in [1:21] do
        for len in [2,4,31] do
          let v : Reference := ⟨16,d,len,0⟩
          let site : Site := ⟨p,d⟩
          let original := copy e h v 31
          for b in [:10] do
            for k in [:9] do
              let target := copy (change e b k) h v 31
              stats := stats.modify 0 (·+1)
              if address 8 a site = address k b site then
                unless target == original do throw <| IO.userError "execution"
                stats := stats.modify 1 (·+1)
                match address 8 a site with
                | .history _ => stats := stats.modify 2 (·+1)
                | .shared j =>
                  stats := stats.modify 3 (·+1)
                  if j < len then stats := stats.modify 4 (·+1)
                | .word _ =>
                  stats := stats.modify 5 (·+1)
                  if original.isSome then stats := stats.modify 6 (·+1)
              else if original.isSome && target == original then
                stats := stats.modify 7 (·+1)
    IO.println <| String.intercalate "," ((a::stats.toList).map toString)

end BKeepStudy

def main (args : List String) : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "standard"
  if args == ["--effects"] then return ← BKeepStudy.effects std
  IO.println "custom,original,varint,kept,before,after,front,skip,streams"
  for n in [0,1,4,126,127,128,129,16383,16384,16385] do
    for custom in [false,true] do
      BKeepStudy.files std n custom
