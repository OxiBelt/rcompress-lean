import RCompress.Formats.Zstd.PatchFixed
import RCompress.Experiments.SixLiterals

namespace RCompress.Zstd.Compact.Cases
open Wire Literals Literals.Lane Huffman

def headers (k n m : Nat) (four : Bool) : List Bytes :=
  if k < 2 then
    (if n < 32 then [little 1 (8*n+k)] else []) ++
    (if n < 4096 then [little 2 (16*n+4+k)] else []) ++
    [little 3 (16*n+12+k)]
  else
    ([(10,3),(14,4),(18,5)] : List (Nat × Nat)).filterMap fun (b,len) =>
      if n < 2^b && m < 2^b && (if four then n ≥ 6 && m ≥ 6 else len == 3) then
        let tag := if four then len-2 else 0
        some (little len (k+4*tag+16*(n+2^b*m)))
      else none

def data (k n : Nat) (four : Bool) : Bytes :=
  let plain := List.replicate n 0
  match k with
  | 0 => plain
  | 1 => [0]
  | 2 => twoWeights++Literals.packStreams binary four plain
  | _ => Literals.packStreams binary four plain

def body (n : Nat) : Option Bytes :=
  if n = 0 then some [0]
  else Seq.standard ((List.range n).map fun i => ⟨if i == 0 then 1 else 0,4,3⟩)

/-- Small-input catalogue. Its caller limits count to 127 and
    the pool size to what all requested header shapes can encode. -/
def choices (k n count : Nat) (four last : Bool) : List Block := Id.run do
  let some seqs := body count | return []
  let bytes := data k n four
  let mut results := []
  for front in headers k n bytes.length four do
    for countBytes in [Seq.writeAmount count,Seq.Count.wide count] do
      let payload := front++bytes++countBytes++seqs.drop 1
      results := Block.mk last 2 payload.length payload :: results
  return results.reverse

def shapes := [(0,false),(1,false),(2,false),(2,true),(3,false),(3,true)]

def prior (k : Nat) : Tracks :=
  { tree := if k == 3 then some binary else none, tables := some Seq.defaults }

end RCompress.Zstd.Compact.Cases
