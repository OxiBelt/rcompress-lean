import RCompress.Formats.Container.PaddingReplace

open RCompress RCompress.Container Container.Stream

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "dictionary"
  IO.println "span,field,payload,pairs,accepted,footer_pairs,footer_accepted,cap_disagreements"
  for n in [1,2,3,4,7,16,63,103,127,128,129,130,255,256,1024,16385,16386,16387] do
    let old : Bytes := List.replicate n 0
    let fresh := Pad.put n
    let mut pairs := 0
    let mut accepted := 0
    let mut footer := 0
    let mut after := 0
    let mut refused := 0
    for c in [Convention.main,.ordering] do
      for relaxed in [false,true] do
        let policy : Policy := {profile := {convention := c,paddingAfterFooter := relaxed}}
        let a := Store.piece [10,20]
        let b := Store.piece [7,8,9]
        let pre := Frame.put (c.encode true) [a]
        let post := Chunk.put b ++ Trailing.appendix ([a]++List.replicate n (.padding 0)++[b])
        let closing := Trailing.appendix [a]
        for tail in [post,post.dropLast,post++[255]] do
          for k in [4,5,6] do
            let x := Extraction.decode policy std k full [pre,old,tail]
            let y := Extraction.decode policy std k full [pre,fresh.take 1,[],fresh.drop 1,tail]
            unless x == y && x.isSome == (k ≥ 5 && tail == post) do
              throw <| IO.userError "before"
            pairs := pairs+1
            if x.isSome then accepted := accepted+1
        let x := Extraction.decode policy std 2 full [pre,closing,old]
        let y := Extraction.decode policy std 2 full [pre,closing,fresh]
        unless x == y && x.isSome == relaxed do throw <| IO.userError "after"
        footer := footer+1
        if x.isSome then after := after+1
        let cap := 48
        let left := Extraction.decode policy std 5 cap [pre,old,post]
        let right := Extraction.decode policy std 5 cap [pre,fresh,post]
        unless left.isSome && right.isSome == (Pad.payload n ≤ cap) do throw <| IO.userError "cap"
        if left != right then refused := refused+1
    IO.println s!"{n},{Pad.widthFor n},{Pad.payload n},{pairs},{accepted},{footer},{after},{refused}"
