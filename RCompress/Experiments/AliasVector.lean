import RCompress.Experiments.AliasEdges
import RCompress.Cost.AliasExtent
import RCompress.Formats.Deflate.Encode

namespace RCompress.Deflate.Variant.Examples
open LZ Wire

def books := [("prefer",short284),("ordinary",short285),("absent",missing285)]

def copy (flag : Bool) (ordinary spare : Bits) := if flag then spare else ordinary

def stream (b : Dynamic.Books) (header : Bits) (n : Nat) (dynamicAlias fixedAlias : Bool) :=
  let a := fixedBlock false (List.replicate n (.lit 200))
  let term := emit b.ll b.dd none
  let phrase := copy dynamicAlias (standard b 1) (alternate b 1)
  let data := a++[false,false,true]++header++phrase++term
  let fill := padding (data.length+3)
  let stored := [false,false,false]++Stored.write fill [1,2,3]
  let last := copy fixedAlias (emit fixedLL fixedD (some (.copy 1 258))) (other fixedLL fixedD 1)
  let bits := data++stored++[true,true,false]++last++emit fixedLL fixedD none
  (pack (bits++List.replicate (padding bits.length) true),fill)

def output (n : Nat) : Bytes := List.replicate (n+258) 200++[1,2,3]++List.replicate 258 3

end RCompress.Deflate.Variant.Examples
