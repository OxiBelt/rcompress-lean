import RCompress.Formats.Container.DirectoryScanner

open RCompress RCompress.Container RCompress.Container.Stream Wire

namespace QRowStudy

def reference (q : Match.Carry) (xs : Bytes) : Option (Match.Carry × Bytes) := do
  let (e,_,tail) ← Entry.parser.run xs
  let out ← Match.push q e
  return (out,tail)

def trial (p n : Nat) : IO Unit := do
  let h := (List.range n).map fun i => UInt8.ofNat (i*139+1)
  let e := Entry.mk p h
  let tail : Bytes := [198,1,9]
  let mut queries := 0
  let mut valid := 0
  let mut splits := 0
  let mut steps := 0
  let mut worst := 0
  for a in [(Varint.put p).length,9].eraseDups do
    for b in [(Varint.put n).length,9].eraseDups do
      let f := Pad.field a p
      let k := Pad.field b n
      let body := f++k++h
      for q in [Match.Carry.pending e [],.future [],.pending ⟨p+1,h⟩ [e],
          .pending ⟨p,h++[0]⟩ [],.pending ⟨p,h.modify (n/2) (· ^^^ 8)⟩ []] do
        let parser := Match.row q
        let xs := body++tail
        let result := parser.feed parser.start xs
        let calls := parser.calls parser.start xs
        let ref := reference q xs
        unless Scanner.finish result == ref && calls+result.2.length == xs.length do
          throw <| IO.userError "entry"
        if let .pending x _ := q then
          let cost := if x.ptr != p then a else if x.head.length != n then a+b
            else if x.head != h then a+b+n/2+1 else a+b+n
          unless calls == cost do throw <| IO.userError "eager"
        for i in [:xs.length+1] do
          let (partialGate,rest) := parser.feed parser.start (xs.take i)
          unless parser.feed partialGate (rest++xs.drop i) == result do
            throw <| IO.userError "remainder"
          splits := splits+1
        queries := queries+1
        if ref.isSome then valid := valid+1
        steps := steps+calls
        worst := max worst calls
  IO.println s!"{p},{n},{queries},{valid},{splits},{steps},{worst}"

end QRowStudy

def main : IO Unit := do
  IO.println "pointer,header_bytes,cases,accepted,splits,total_calls,peak_calls"
  for p in [0,5,127,128,16384,2^56,2^63-1] do
    for n in [0,1,2,3,4,63,127,128,261] do QRowStudy.trial p n
