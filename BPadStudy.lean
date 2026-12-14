import RCompress.Core.RephaseEdit
import RCompress.Formats.Brotli.Header

open RCompress Wire FirstPad Brotli

namespace BPadStudy

def fixture (n : Nat) : Bits :=
  (List.range n).map fun i => (i*i + 17*i + 5)%11 < 6

def observe (large : Bool) (n : Nat) : IO Unit := do
  let levels := (List.range (if large then 53 else 15)).map fun i => Window.mk (i+10) large
  let mut tests := 0
  let mut words := 0
  let mut early := 0
  let mut kept := 0
  let mut shorter := 0
  let mut longer := 0
  let mut rounds16 := 0
  let mut maxChange := 0
  for old in levels do
    let a := old.wire
    for fresh in levels do
      let b := fresh.wire
      for pos in [:8] do
        let pre := fixture (n+pos)
        for rest in [[],[39,117,21,238,19,7]] do
          let cut := if rest.isEmpty then none else some pre.length
          let body := if rest.isEmpty then pre else pre ++ zeros (a.length+pre.length) ++ unpack rest
          let src := pack (a ++ body)
          let expected := pack (b ++ pre) ++ rest
          let ref := change src a.length pre.length b
          unless expected == ref && pack (b ++ adjust a.length b.length cut body) == expected do
            throw <| IO.userError "padding"
          let input := src.toArray
          for width in [1,2,8,16,32] do
            let plan := advise input a.length pre.length b width
            unless plan.apply input == expected && plan.skip ≤ src.length &&
                plan.prefixBytes.length ≤ extent b.length pre.length do
              throw <| IO.userError "patch"
            if width == 16 then
              tests := tests+1
              words := words+plan.prefixBytes.length
              kept := kept+(src.length-plan.skip)
              rounds16 := rounds16+LZ.rounds width plan.prefixBytes.length
              if a.length == b.length then
                early := early+1
                if plan.skip > 2 then throw <| IO.userError "same width"
              if expected.length < src.length then shorter := shorter+1
              if expected.length > src.length then longer := longer+1
              maxChange := max maxChange (max (expected.length-src.length) (src.length-expected.length))
  IO.println s!"{large},{n},{tests},{early},{words},{kept},{rounds16},{shorter},{longer},{maxChange}"

end BPadStudy

def main : IO Unit := do
  IO.println "large,start,tests,equal_width,written,retained,waves16,shorter,longer,max_delta"
  for n in [0,8,128] do
    BPadStudy.observe false n
    BPadStudy.observe true n
