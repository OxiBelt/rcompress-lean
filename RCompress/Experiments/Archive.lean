import RCompress.Experiments.Container
import RCompress.Experiments.Interrupt
import RCompress.Formats.Container.Roundtrip
import RCompress.Algorithms.SharedEncode

namespace RCompress.Experiments.Box
open Container

def keepPair (word : Bytes) (cut left right : Nat) (sibling : Bool := false) : Bytes :=
  let a := data (if sibling then .whole else .first) (word.take cut) (.br left)
  let b := data (if sibling then .whole else .last) (word.drop cut) (.keep right)
  if sibling then Builder.emit {} [a,.padding 0,b]
  else Frame.put 0 [a,.padding 0,b]

def rawRepeat (rep : Bytes) (n : Nat) : Bytes :=
  let d := rep.length
  Builder.emit {} [
    data .whole rep .raw hiddenFlags,
    data .whole (Shared.encode rep.toArray d n) (.shared n [⟨false,.resource 5⟩])]

def nameFields := [named "word",MetaField.mtime (-1),custom [42]]
def tailFields := [custom [81,82,83]]
def prefixCopy := [named "word",custom [42]]
def visibleData : Bytes := [65,66,65,66,65]

def annotated (key : Highway.Lanes) : List Piece :=
  let initial := Metadata.put prefixCopy
  let finalPart := Metadata.put tailFields
  let joined := Brotli.directStore (initial ++ finalPart)
  let cut := initial.length+3
  [.padding 1,data .whole [9,10] .raw hiddenFlags,metadata .global [custom [0]],metadata .metadata nameFields,
   data .first (Interrupt.five.take 10) (.br 2),.padding 0,
   data .middle [] (.keep 0),
   data .last (Interrupt.five.drop 10) (.keep 3)
     ⟨false,some (Highway.digest key visibleData)⟩,
   metadata .post tailFields,
   Piece.item ⟨.repeated false,.br initial.length⟩ (joined.take cut),
   Piece.item ⟨.repeated true,.keep finalPart.length⟩ (joined.drop cut)]

def charge (ps : List Piece) :=
  (ps.map fun v => match v with
    | .content h _ bytes => h.codec.count.getD bytes.length
    | _ => 0).sum

end RCompress.Experiments.Box
