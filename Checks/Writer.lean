import Checks.Common

namespace Checks
open RCompress Wire Deflate

def widths : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [1,4,7,9].flatMap fun w => (widths n).map (w::·)

def writer : IO Unit := do
  let mut cases := 0
  let mut options := 0
  let mut wins := 0
  for n in [:7] do
    for ws in widths n do
      for phase in [:8] do
        for cap in [16,24,32] do
          let initial : Grouping.State := ⟨phase,0⟩
          let choices := Grouping.all cap initial ws
          let selected := Grouping.plan cap initial ws
          let reserved := ws.foldl (Grouping.reserve cap) ⟨initial,0⟩
          verify "writer optimum" ((choices.map Grouping.State.total).min? == some selected.total)
          verify "writer occupancy" (selected.used ≤ cap && selected.total ≤ reserved.state.total)
          if selected.total < reserved.state.total then wins := wins+1
          cases := cases+1
          options := options + choices.length
  for n in [3:259] do
    let x := Arithmetic.length n
    verify "length table inversion" (x == Arithmetic.Cell lengths n)
    let field := Packed.token (.copy 1 n)
    verify "packed length" (field.bits == emit fixedLL fixedD (some (.copy 1 n)))
  for d in [1:32769] do
    let x := Arithmetic.distance d
    verify "distance table inversion" (x == Arithmetic.Cell offsets d)
    let field := Packed.token (.copy d 258)
    verify "packed distance" (field.bits == emit fixedLL fixedD (some (.copy d 258)))
  for n in [0,1,2,8,88,256,258,259,999,4096] do
    let xs := (List.range n).map (fun i => UInt8.ofNat (i*i/73))
    for d in [0,1,8,64] do
      let ts := LZ.Graph.encode limits 128 d [] xs
      let expected := serializeFixed ts
      for cap in [38,48,57,64] do
        let w := Packed.part cap Packed.begin ts
        let got := Packed.close cap w
        verify "writer equivalence" (got == expected && w.pending.size ≤ cap)
        verify "streamed token groups"
          (Packed.close cap (Packed.part cap (Packed.part cap Packed.begin (ts.take (ts.length/2)))
            (ts.drop (ts.length/2))) == expected)
      let chosen := Packed.tuned 128 d xs
      verify "stored alternative" (chosen.length == min (store xs).length expected.length)
      verify "packed decoder" (inflate n chosen == some xs)
      verify "gzip indexed compression" (Gzip.decode n (Packed.gzip 128 d xs) == some xs)
      verify "zlib indexed preset" (Zlib.decode (some xs) n (Packed.zlib 128 d (some xs) xs) == some xs)
  IO.println s!"checked {cases} writer problems, {options} schedules, {wins} fewer drains"

end Checks
