import RCompress.Algorithms.FooterProbe
import RCompress.Algorithms.ExactPadding

open RCompress Container

namespace CFooterStudy

def oracle (xs : Bytes) : List (Footer × Nat) :=
  (List.range (xs.length+1)).filterMap fun n => do
    let c ← Chunk.parser.all (xs.drop (xs.length-n))
    let .footer f := c.value | none
    return (f,n)

def test (bytes : Bytes) : IO (Option (Footer × Nat)) := do
  let hit := Footer.locateEnd bytes.toArray
  unless hit.toList == oracle bytes do throw <| IO.userError "suffix agreement"
  return hit

def build (u a b : Nat) (f : Footer) :=
  Pad.field u (1+a+b) ++ [10] ++ (Pad.field a f.size).reverse ++
    (Pad.field b f.directory).reverse

def check (d : Nat) : IO Unit := do
  let mut controls := 0
  let mut mutations := 0
  let mut lost := 0
  let mut replacement := 0
  let before : Bytes := [0,0,19,10,128,255,0,0,1,128]
  for a in [1:10] do
    for b in [1:10] do
      for f in [Footer.mk 0 0,⟨128^a-1,128^b-1⟩,⟨min 127 (128^a-1),73⟩] do
        let wire := build d a b f
        let answer ← test (before++wire)
        unless answer == some (f,wire.length) do throw <| IO.userError "footer"
        controls := controls+1
        for i in [:wire.length] do
          let changed ← test (before++wire.modify i (· ^^^ 128))
          mutations := mutations+1
          if changed.isNone then lost := lost+1
          else if changed != answer then replacement := replacement+1
  IO.println s!"{d},{controls},{mutations},{lost},{replacement}"

end CFooterStudy

def main : IO Unit := do
  IO.println "length_bytes,controls,flips,absent,replaced"
  for d in [1:10] do CFooterStudy.check d
