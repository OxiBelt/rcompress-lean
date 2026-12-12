import RCompress.Formats.Container.Metadata

namespace RCompress.Experiments.Box
open Wire Container

def plainFlags : Flags := ⟨false,none⟩
def hiddenFlags : Flags := ⟨true,none⟩

def data (p : Part) (xs : Bytes) (codec : Codec := .raw) (flags : Flags := plainFlags) :=
  Piece.item ⟨.data p flags,codec⟩ xs

def named (value : String) : MetaField := ⟨105,100,value.toUTF8.toList⟩
def custom (value : Bytes) : MetaField := ⟨65,66,value⟩

def metadata (kind : Kind) (fields : List MetaField) :=
  Piece.item ⟨kind,.raw⟩ (Metadata.put fields)

def exampleRefs : List Ref :=
  [⟨false,.resource 5⟩,⟨true,.hash (List.range 32 |>.map UInt8.ofNat)⟩,⟨false,.chunk 42⟩]

/-- A syntax fixture for all 11 tags. Directory and digest values are
    intentionally unrelated to the contents. This must not be extracted. -/
def syntaxPieces : List Piece :=
  [.padding 0,metadata .metadata [named "record",.mtime (-42)],
   data .whole [1,2,3] .raw ⟨true,some (List.replicate 32 3)⟩,
   data .first [1] (.br 2) hiddenFlags,
   data .middle [2] (.keep 8),
   data .last [3] (.shared 12 exampleRefs) ⟨false,some (List.replicate 32 7)⟩,
   metadata .post [custom []],metadata .global [custom [2]],
   metadata (.repeated false) [named "record"],
   .directory ⟨42,[⟨5,[255]⟩]⟩,.footer ⟨0,16000⟩]

def short (xs : Bytes) := Frame.put 0 [data .whole xs]

/-- Nonminimal outer length and nonminimal uncompressed size. -/
def redundant : Bytes := Frame.signature ++ [0, 0x85,0, 2,2,0x80,0,0]

end RCompress.Experiments.Box
