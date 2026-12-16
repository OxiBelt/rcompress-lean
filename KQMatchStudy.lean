import RCompress.Formats.Zstd.Templates.PriceTies
import RCompress.Formats.Zstd.Templates.Schedule.FrameCost

open RCompress Zstd Huffman Templates Templates.Schedule

namespace KQMatchStudy

/-- Directly enumerate bytes with a full table scan at each node.
    For the constant runs in the workload also try raw and RLE. -/
def spell (s : State) : List Bytes → List Bytes
  | [] => [[]]
  | x::xs =>
    let last := xs.isEmpty
    let raw : Block := ⟨last,0,x.length,x⟩
    let run : Block := ⟨last,1,x.length,[x.headD 0]⟩
    let basics := if x == List.replicate x.length (x.headD 0) then [raw,run] else [raw]
    let plain := basics.flatMap fun b => (spell s xs).map (b.bytes++·)
    plain ++ (List.finRange 241).flatMap fun a =>
      if x.all (fun c => decide (Pairs.Inside a c)) then
        let plans := if s == some a then [true,false] else [true]
        plans.flatMap fun fresh =>
          let b := (Plan.mk a fresh).block last x
          (spell (some a) xs).map (b.bytes++·)
      else []

def words (letters : List Bytes) : Nat → List (List Bytes)
  | 0 => [[]]
  | n+1 => (words letters n).flatMap fun w => letters.map (·::w)

end KQMatchStudy

def main : IO Unit := do
  let letters : List Bytes := [List.replicate 20 0,[0,255],Tie.xs,
    List.replicate 36 241 ++ [255],List.replicate 39 230 ++ [245]]
  IO.println "chunks,cases,spelledFrames,optimalTies,rawBytes,optimalBytes,peakSaving"
  for n in [1,2,3] do
    let cases := KQMatchStudy.words letters n
    let mut count := 0
    let mut ties := 0
    let mut raw := 0
    let mut win := 0
    let mut peak := 0
    for xs in cases do
      let bodies := KQMatchStudy.spell none xs
      let frames := bodies.map (plainHeader.bytes++·)
      let best := frame xs
      let lengths := frames.map List.length
      unless lengths.min? == some best.length && frames.contains best do
        throw <| IO.userError "size or spelling"
      count := count+frames.length
      if lengths.count best.length > 1 then ties := ties+1
      let bytes := 6+baseline (jobs xs)
      raw := raw+bytes
      win := win+best.length
      peak := max peak (bytes-best.length)
    IO.println s!"{n},{cases.length},{count},{ties},{raw},{win},{peak}"
