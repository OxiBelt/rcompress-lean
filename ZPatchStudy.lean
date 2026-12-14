import RCompress.Experiments.CompactBlocks

open RCompress Zstd Zstd.Compact
namespace ZPatchStudy

def view (z : Option (Bytes × Tracks)) :=
  z.map (fun (x,t) => (x,t.repeats,t.tables,t.tree.map fun (b : Huffman.Book) => (b.widths,b.depth)))

def context : Context := { window := 4096 }

def compare (p : Seq.Count.Rule) (s : Tracks) (k : Nat) (b : Block) : IO Bool := do
  let src := step p context s [] k b
  let c := patch p b
  let tgt := part context s [] k c
  unless view src == view tgt && patch p c == c && c.last == b.last && c.kind == b.kind &&
      c.bytes.length ≤ b.bytes.length && b.bytes.length ≤ c.bytes.length+3 do
    throw <| IO.userError "preservation"
  return src.isSome

def valid (kind : Nat) (four : Bool) : IO Unit := do
  let mut counts := #[0,0,0,0]
  let mut rejected := 0
  for n in [6,7,15,31,32,64] do
    for q in [0,1,3,8,127] do
      let cases := Cases.choices kind n q four true
      let some short := cases.head? | throw <| IO.userError "empty"
      for b in cases, i in [:cases.length] do
        let dst := patch .numeric b
        unless dst == short && (← compare .numeric (Cases.prior kind) (n+3*q) b) do
          throw <| IO.userError "minimum"
        let diff := b.bytes.length-dst.bytes.length
        counts := counts.modify diff (·+1)
        let accepted ← compare .firstByte (Cases.prior kind) (n+3*q) b
        let wideZero := q == 0 && i%2 == 1
        if accepted == wideZero then throw <| IO.userError "default"
        if !accepted then rejected := rejected+1
        if ← compare .numeric (Cases.prior kind) (n+3*q-1) b then
          throw <| IO.userError "credit"
  IO.println s!"{kind},{four},{counts[0]!},{counts[1]!},{counts[2]!},{counts[3]!},{rejected}"

def altered : IO Unit := do
  let mut trials := 0
  let mut accepted := 0
  for (kind,four) in Cases.shapes do
    for q in [0,1] do
      let some b := (Cases.choices kind 7 q four false).getLast? | throw <| IO.userError "layout"
      let mut wires := (List.range (b.size+1)).map (fun i => b.payload.take i)
      for i in [:b.size] do
        for j in [:8] do wires := b.payload.modify i (· ^^^ (1 <<< UInt8.ofNat j))::wires
      for payload in wires do
        for p in [Seq.Count.Rule.firstByte,.numeric] do
          let ok ← compare p (Cases.prior kind) 128 {b with size := payload.length,payload}
          if ok then accepted := accepted+1
          trials := trials+1
  IO.println s!"{trials} probes, {accepted} accepted, {trials-accepted} failed"

end ZPatchStudy

def main (args : List String) : IO Unit := do
  if args == ["--oracle"] then return ← ZPatchStudy.altered
  IO.println "kind,four,same,save_one,save_two,save_three,wide_zero"
  for (kind,four) in Cases.shapes do ZPatchStudy.valid kind four
