import RCompress.Formats.Container.RawPeak

open RCompress RCompress.Container RCompress.Container.Stream Wire
namespace KRawStudy

def run (s : Brotli.Standard) (w : Nat) (name : String) (v : Piece) : IO Unit := do
  let n := v.put.length
  if n ≥ 128^w then return
  let field := Varint.Stream.Terminal.expand w n
  let data := field++v.put
  let some (c,_,[]) := Chunk.parser.run data | throw <| IO.userError "parse"
  let some start := (Extraction.driver {} s 3000).beginFrame 4 | throw <| IO.userError "flags"
  let u : Route.Position := (5,start)
  let d := Pressure.Buffered.reader {} s 3000 3000
  let some next := d.finish (.boundary u) data | throw <| IO.userError "run"
  let future := Pressure.owed next
  let fee := fun flag => Occupancy.peak d (Pressure.Buffered.live flag) (.boundary u) data
  let path := Packed.consumer {} s 3000 3000
  let packed := Occupancy.peak path Pressure.packed (.boundary u) data
  let some live := path.finish (.boundary u) data | throw <| IO.userError "new"
  let raw := fee true
  let equal := fee false
  unless raw == Pressure.Buffered.price true 0 future c &&
      equal == Pressure.Buffered.price false 0 future c &&
      packed == Pressure.localPeak 0 future c && future == Pressure.owed live &&
      packed ≤ equal && equal ≤ raw && raw ≤ equal+w do
    throw <| IO.userError "peak"
  IO.println s!"{name},{n},{w},{future},{raw},{equal},{packed},{raw-equal},{equal-packed}"

end KRawStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let entries := (List.range 16).map fun i => Entry.mk (100+4*i) [3,2,0,0]
  let fixtures : List (String × Piece) :=
    [("none",.padding 0),("one",.padding 1),("run",.padding 100),("large",.padding 128),
     ("empty",Store.piece []),("short",Store.piece [0,1,2]),
     ("long",Store.piece (List.replicate 160 42)),("index",.directory ⟨0,entries⟩)]
  IO.println "body,bytes,width,after,old,old_fixed,packed,field_saving,stream_saving"
  for w in [1:10] do
    for (name,v) in fixtures do KRawStudy.run std w name v
