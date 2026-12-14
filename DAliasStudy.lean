import RCompress.Cost.AliasOccurrence

open RCompress Deflate Wire LZ
namespace DAliasStudy

def lenCases : IO Unit := do
  for count in [:32] do
    let tail : Bits := low 8 171
    let bits := low 5 count++tail
    unless Variant.readLength 27 bits == some (227+count,tail) &&
        Band.parse lengths 27 bits == (if count == 31 then none else some (227+count,tail)) do
      throw <| IO.userError "offset"
    for i in [:5] do
      unless (Variant.readLength 27 (bits.take i)).isNone do throw <| IO.userError "truncation"

def span (d : Nat) (tail : Bits) : IO (Nat × Nat) := do
  let short := emit fixedLL fixedD (some (.copy d 258))
  let wide := Variant.other fixedLL fixedD d
  let goal := some (some (Token.copy d 258),tail)
  unless Variant.read fixedLL fixedD (short++tail) == goal &&
      Variant.read fixedLL fixedD (wide++tail) == goal &&
      readItem fixedLL fixedD (short++tail) == goal &&
      readItem fixedLL fixedD (wide++tail) == none &&
      wide.length == short.length+5 do throw <| IO.userError "profile"
  return (short.length,wide.length)

end DAliasStudy

def main : IO Unit := do
  DAliasStudy.lenCases
  IO.println "index,low,high,count,short_bits,wide_bits"
  for (index,b) in offsets.zipIdx.map Prod.swap do
    let mut total := (0,0)
    for d in [b.base:b.last+1] do
      let (a,c) ← DAliasStudy.span d (low 8 (d%256))
      total := (total.1+a,total.2+c)
    IO.println s!"{index},{b.base},{b.last},{b.last+1-b.base},{total.1},{total.2}"
  for k in [30,31] do
    let bits := fixedWord 284++low 5 31++high 5 k++low 16 0
    unless (Variant.read fixedLL fixedD bits).isNone do throw <| IO.userError "reserved"
