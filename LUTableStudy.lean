import RCompress.Formats.Brotli.Reference.SingleTree

open RCompress Brotli Brotli.Encode Brotli.Singleton

def main : IO Unit := do
  IO.println "profile,postfix,directNibble,alphabet,valid,refused,controlBits,bookBits"
  for l in [false,true] do
    for c in configs do
      let p := params l c
      let mut allowed := 0
      let w := if l then extendedWindow else normalWindow
      let desc : Choice := ⟨w,c,⟨0,0⟩⟩
      for tag in [:p.alphabet] do
        let b := distanceBookOK p (.single tag)
        unless b == decide (p.allowed tag) do throw <| IO.userError "active"
        if b then allowed := allowed+1
      unless (desc.books 31).length == 43+field l c do throw <| IO.userError "overhead"
      IO.println s!"{l},{c.1.val},{c.2.val},{p.alphabet},{allowed},{p.alphabet-allowed},{desc.controls.length},{(desc.books 31).length}"
