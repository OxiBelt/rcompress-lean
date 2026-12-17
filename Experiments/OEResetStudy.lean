import RCompress.Formats.Container.Rolling.RetiredDebt

namespace Experiments.OEResetStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "size,claimed,closed,queued,attempts,kept,fresh,refused"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let src := Brotli.ordinary std
  let kind := Container.Kind.data .whole ⟨false,none⟩
  for n in [1,1008,4096] do
    let raw := Brotli.Rolling.Echo.begin ⟨10,false⟩ (List.replicate n 37)
    for count in [0,1,n/2,n] do
      for done in [true,false] do
        let wire := if done then raw++[3] else raw
        let some (a,_) := advance (start .terminal n std.context src false) wire count |
          throw <| IO.userError "initial"
        let old : Running := some ⟨a,false⟩
        let mut kept := 0
        let mut starts := 0
        let mut rejected := 0
        for codec in [Container.Codec.keep 0,.br 0,.shared 0 []] do
          match setup .powers (n-count) {} std {} 99 kind old codec with
          | none => rejected := rejected+1
          | some (x,_) =>
            unless x.held == debt old && x.pending.rear.length == rear old do
              throw <| IO.userError "balance"
            if let .keep .. := codec then kept := kept+1 else starts := starts+1
        unless starts == (if done && count == n then 2 else 0) do
          throw <| IO.userError "reset"
        IO.println s!"{n},{count},{a.closed},{a.held},3,{kept},{starts},{rejected}"

end Experiments.OEResetStudy
