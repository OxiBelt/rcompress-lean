import RCompress.Experiments.Archive
import RCompress.Experiments.FooterPairs

namespace RCompress.Container.Access.Examples

/-- At offset five, an eleven-byte directory pointing at the
    following resource. Both chunks retain redundant length bytes. -/
def early (flags : UInt8) : Bytes :=
  Frame.signature ++ [flags,137,0,9,0,16,5,131,0,2,0,0,131,0,2,0,0] ++
    Chunk.put (.footer ⟨0,5⟩)

def copiedWrong (flags : UInt8) := (early flags).set 11 3

def sizes := [0,1,120,124,125,126,127,128,16380,16381,16382,65535,1048576]

def key := Highway.packet ((List.range 32).map UInt8.ofNat)

def inputs (p : Profile) :=
  [("compact",Store.compact p [1,2,3]),
   ("missing",Footer.Pairs.first.set 4 (p.convention.encode true)),
   ("early",early (p.convention.encode true)),
   ("annotated",Builder.emit p (Experiments.Box.annotated key))] ++
  sizes.map (fun n => (s!"bytes-{n}",Store.complete p (List.replicate n 7))) ++
  [1,2,8,31,128,1024].map fun n =>
    (s!"items-{n}",Builder.emit p (List.replicate n (Store.piece [65,66,67,68])))

end RCompress.Container.Access.Examples
