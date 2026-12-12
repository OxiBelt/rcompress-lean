import RCompress.Formats.Shared.References

namespace RCompress.Experiments.SharedVectors
open Shared Wire

def words (a b : String) : Words :=
  ⟨1 :: List.replicate 27 0, (a ++ b).toUTF8.toList⟩

def simple : Recipes := ⟨[],[⟨0,0,0⟩],[]⟩

def variants : Recipes :=
  ⟨[[40],[41]], [⟨0,1,0⟩,⟨2,2,21⟩,⟨2,2,22⟩,⟨2,2,20⟩], [0,1,65535,0]⟩

def custom : File :=
  ⟨[],⟨[words "abcd" "efgh", words "ijkl" "mnop"], [simple,variants],
    ⟨[⟨0,0⟩,⟨1,1⟩,⟨2,2⟩],some (1 :: List.replicate 63 0)⟩⟩⟩

/-- A three-byte older history makes the final two output bytes
    available without referring to the current command's output. -/
def cross (distance : Nat) : Bytes :=
  let a := Brotli.rawBlock 1 [65,66,67]
  let q := One.q 4
  let b := Brotli.Uniform.finalHeader 4 ++
    (Brotli.Uniform.triple false 0 q (One.tag distance) ++ (Brotli.tailOf q ++ One.payload distance))
  pack (false :: (a ++ b))

def builtins : File := ⟨[],⟨[],[simple],⟨[⟨0,1⟩],none⟩⟩⟩

def badOp (recipe : Recipes) : File := {builtins with tables :=
  {builtins.tables with recipes := [recipe]}}

def allOps : Recipes :=
  ⟨[],(List.range 23).map fun i => ⟨0,0,UInt8.ofNat i⟩, List.replicate 21 0 ++ [32768,65535]⟩

def minimal : Bytes := [0x91,0,0,0,0]

end RCompress.Experiments.SharedVectors
