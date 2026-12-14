import RCompress.Cost.AliasSearch

open RCompress Wire LZ Deflate Deflate.Variant Deflate.Variant.Enumeration

namespace DOracleStudy
open Small

def tokensOf (v : Case) :=
  List.replicate v.a (Token.lit 0) ++ List.replicate v.b (.lit 1) ++
  List.replicate v.c (.lit 2) ++ List.replicate v.d (.lit 3) ++ List.replicate v.short (.copy 1 257)

def realize (v : Case) (flags : List Bool) (ws : List Nat) (low : Nat) : IO Unit := do
  let [a,b,c,d,e,f,g] := ws | throw <| IO.userError "wrong vector"
  let widths := [a,b,c,d] ++ List.replicate 252 0 ++ [e] ++ List.replicate 27 0 ++ [f,g]
  let some book := Dynamic.make .complete 286 (widths++[1]) | throw <| IO.userError "book"
  let init := (tokensOf v).flatMap fun t => emit book.ll book.dd (some t)
  let copies := flags.flatMap fun alt =>
    if alt then alternate book 1 else Variant.standard book 1
  let body := init ++ copies ++ emit book.ll book.dd none
  let suffix := Wire.low 17 13963
  let ts := tokensOf v ++ List.replicate v.long (.copy 1 258)
  let out := List.replicate v.a (0 : UInt8) ++ List.replicate v.b 1 ++ List.replicate v.c 2 ++
    List.replicate (v.d + 257*v.short + 258*v.long) 3
  unless body.length == low && tokens book.ll book.dd (ts.length+1) (body++suffix) == some (ts,suffix) &&
      expand book.ll book.dd 1 [] out.length (body++suffix) == some (out,suffix) do
    throw <| IO.userError "witness"

def check (cases : List (List Bool × List Nat)) (v : Case) : IO Unit := do
  let ts := tokensOf v ++ List.replicate v.long (.copy 1 258)
  let some (fs,ws) := cases.minOn? (fun p => Small.bill v p.1 p.2)
    | throw <| IO.userError "empty"
  let low := Small.bill v fs ws
  let chosen := Learn.fast ts
  let exhaustiveCost := rate (exhaustive ts)
  let mut mixed := 0
  let mut ties := 0
  let some (_,words) := (cases.filter fun p => !(p.1.contains true)).minOn?
      (fun p => Small.bill v p.1 p.2) | throw <| IO.userError "no strict data"
  let ordinary := Small.bill v (List.replicate v.long false) words
  for (f,w) in cases do
    let cost := Small.bill v f w
    if cost == low then
      ties := ties+1
      if f.contains false && f.contains true then mixed := mixed+1
  unless low == chosen.length && low == exhaustiveCost &&
      ordinary == (Learn.data false ts).length &&
      (Learn.plan ts).use284 == (low < ordinary) && (schedules ts).length == 2^v.long do
    throw <| IO.userError s!"price {repr v}"
  realize v fs ws low
  IO.println s!"{v.a},{v.b},{v.c},{v.d},{v.short},{v.long},{(schedules ts).length},{cases.length},{ties},{mixed},{ordinary},{low}"

end DOracleStudy

def main : IO Unit := do
  IO.println "a,b,c,d,count257,count258,schedules,combinations,minimizers,mixed_minimizers,strict,best"
  for m in [:7] do
    let cases := Small.catalogue m
    for (a,b,c,d,k) in [(1,1,1,1,1),(2,3,5,8,17),(1,2,3,5,13),
        (1,1,2,4,80),(3,5,8,13,80),(4,16,32,64,128)] do
      DOracleStudy.check cases ⟨a,b,c,d,k,m⟩
