import RCompress.Formats.Container.ActiveChunk

open RCompress RCompress.Container RCompress.Container.Stream

namespace LActiveStudy

def tests (p : Profile) (label : String) (source : Bytes) : IO Unit := do
  let mut inside := 0
  let mut peak := 0
  let mut slack := 0
  let mut lengths := 0
  let mut total := 0
  for cap in [0,4,16,full] do
    for i in [0:source.length+1] do
      let xs := source.take i
      let parts := [xs.take (i/2),[],xs.drop (i/2)]
      let state := collect.paused cap parts
      total := total+1
      match state with
      | some (.header r) =>
        unless xs++r == Frame.signature do throw <| IO.userError "signature"
      | some (.words (.inside (pos,(flags,rev)) t)) =>
        let complete := Frame.parse (xs.take pos)
        let unread := xs.drop pos
        let active := (chunk cap).feed (chunk cap).start unread
        unless pos < xs.length && complete == some ⟨flags,rev.reverse⟩ &&
            Trials.project active.1 == Trials.project (.need t) && active.2.isEmpty &&
            retained t ≤ unread.length && unread.length < 9+min full cap &&
            (collect.packets cap parts).isNone do throw <| IO.userError "partial"
        inside := inside+1
        peak := max peak (retained t)
        slack := max slack unread.length
        if t.isLeft then lengths := lengths+1
      | _ => pure ()
  IO.println s!"{label},{p.convention == .ordering},{p.paddingAfterFooter},{total},{inside},{lengths},{peak},{slack}"

end LActiveStudy

def main : IO Unit := do
  IO.println "case,ordering_bit,padding,tests,inside,length_wait,peak_retained,longest_suffix"
  for c in [Convention.main,.ordering] do
    for pad in [false,true] do
      let p : Profile := ⟨c,pad⟩
      for (name,xs) in LayoutTests.files p do LActiveStudy.tests p name xs
  LActiveStudy.tests {} "nine" (Frame.signature++[0]++List.replicate 8 128++[0])
