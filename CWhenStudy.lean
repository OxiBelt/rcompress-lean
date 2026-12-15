import RCompress.Formats.Gzip.HeaderPolling

open RCompress Wire Gzip Gzip.Resume.Language Gzip.Resume.Language.Poll
namespace CWhenStudy

def trial (label : String) (header : Header) (small : Bool) : IO Unit := do
  let h := header.bytes
  let suffix := List.replicate 68 (35 : UInt8)
  let data := h++suffix
  unless readHeader data == some (header,suffix) do throw <| IO.userError "header"
  for cap in [1,4,16,64] do
    if pos : 0 < cap then
      let mut best := h.length+1
      let allowances := if small then List.range (min 8 cap) else [0,1,3,7,15,31,63].filter (· < cap)
      for allowance in allowances do
        let limit : Budget := ⟨cap,allowance,pos⟩
        let (calls,gate,rest) := drive limit data
        let mut checked := 0
        let mut other := calls.length
        if small then
          unless calls == longest limit h 0 do throw <| IO.userError "trace"
          if cap ≤ 4 then
            let candidates := enumerate limit h 0 h.length
            checked := candidates.length
            let some leader := candidates.minOn? List.length | throw <| IO.userError "empty"
            other := leader.length
            unless candidates.contains calls do throw <| IO.userError "missing"
        unless gate == .accept () && rest == suffix && calls.length == other &&
            calls.sum ≥ h.length && calls.sum ≤ h.length+allowance && calls.length ≤ best &&
            calls.all (fun x => 0 < x && x ≤ cap) do throw <| IO.userError "policy"
        let efficient := decide (calls.length < best)
        best := calls.length
        IO.println s!"{label},{h.length},{cap},{allowance},{calls.length},{calls.sum-h.length},{efficient},{checked}"
    else throw <| IO.userError "cap"
  (← IO.getStdout).flush

end CWhenStudy

def main : IO Unit := do
  IO.println "case,bytes,cap,allowance,requests,actual_read_ahead,efficient,enumerated"
  CWhenStudy.trial "bare" {} true
  CWhenStudy.trial "crc" { base := {flags := 2} } true
  CWhenStudy.trial "one" { base := {flags := 8} } true
  CWhenStudy.trial "zero-extra" { base := {flags := 4} } true
  CWhenStudy.trial "short" (Experiments.OptionalHeaders.metadata 31 false) false
  CWhenStudy.trial "opaque" (Experiments.OptionalHeaders.metadata 6 true) false
  CWhenStudy.trial "long-name" (Experiments.OptionalHeaders.metadata 8 true) false
  CWhenStudy.trial "all" (Experiments.OptionalHeaders.metadata 31 true) false
