import RCompress.Formats.Zstd.LiteralEncode
import RCompress.Formats.Zstd.PlainEncode

namespace RCompress.Experiments.Weights
open Zstd Huffman

def exampleHeader : Bytes := [132,67,32,16]

def exampleRead (xs : Bytes) : Option Bytes := do
  let (book,_) ← readBook exampleHeader
  readStream book.alphabet 4 xs

/-- RFC 8878 tables 25 and 26 disagree on symbols 4 and 5. -/
theorem example_order :
    exampleRead [16,13] = some [0,1,5,4] ∧ exampleRead [1,13] = some [0,1,4,5] := by
  decide +kernel

def sparse := List.replicate 97 0 ++ [1]
def sparseTable : FSE.Description := ⟨5,[31,1]⟩

theorem direct_size : (directWeights sparse).length = 50 := by
  rw [directWeights,List.length_append,Wire.little_length,nibble_count]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem compact : compressedWeights sparseTable sparse = some [4,224,15,129,81] := by
  decide +kernel

def sample : Bytes := "ababbaab".toUTF8.toList

def demo (direct four : Bool) : Option Bytes := do
  let desc ← if direct then some (directWeights sparse) else compressedWeights sparseTable sparse
  let (book,_) ← readBook desc
  let payload := Literals.fresh book desc four sample ++ [0]
  return plainHeader.bytes ++ (Block.mk true 2 payload.length payload).bytes

end RCompress.Experiments.Weights
