import RCompress.Formats.Shared.Search.Share.BeforeOpening

namespace Experiments.LZLocalStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

open Shared.Search.Share

open Shared.Search.Share.Pricing

def run : IO Unit := do
  let j : Job := ⟨⟨[],.moving true,[]⟩,[(0,0)]⟩
  IO.println "project,rows,scan,post,shared,tiesLocal,tiesShared"
  for a in [:33] do
    let mut scan := 0
    let mut post := 0
    let mut opens := 0
    let mut first := 0
    let mut second := 0
    for p in [:33] do
      for q in [:33] do
        let t : Tariff := ⟨0,fun _ side => match side with
          | .scan => p
          | .post => q
          | .project => a⟩
        let selected := t.enabled j
        unless [p,q,a].min? == some (t.bill j selected) &&
            [p,q].min? == some (t.bill j (t.closed j)) do throw <| IO.userError "order"
        match selected with
        | .scan => scan := scan+1
        | .post => post := post+1
        | .project => opens := opens+1
        if p == q then first := first+1
        if min p q == a then second := second+1
    IO.println s!"{a},1089,{scan},{post},{opens},{first},{second}"

end Experiments.LZLocalStudy
