import RCompress.Formats.Brotli.AddressCoding
import RCompress.Experiments.Brotli

open RCompress Brotli Resize Wire Experiments

namespace BAuditStudy

def attempt (s : Standard) (n : Nat) (r : Nat) : IO Unit := do
  let env := { Br.standardEnv s with sources := Br.emptyStatic }
  let commands : Category := {
    size := 2, codes := some ⟨.single 1,.single 0⟩,remaining := n }
  let books : Coding := ⟨⟨0,0,false⟩,#[0],Array.replicate 64 0,#[0,0,0,0],
    #[.single 65],#[.single (tagOf ⟨0,4,true⟩),.single (tagOf ⟨1,2,true⟩)],#[.single 0]⟩
  let answer := Resize.audit env books {commands} {} 1 [false,false,true] r
  unless answer.map Observed.forget == Br.silentThenLiteral s n &&
      answer.map (·.peak) == some r do throw <| IO.userError "silent"
  let empty := Br.oneCommand 0 ⟨0,4,true⟩ 0
  unless (coded env {} 1 empty r).isNone do throw <| IO.userError "stalled"

def test (s : Standard) (lz : Nat) : IO Unit := do
  let env := { Br.standardEnv s with sources :=
    { ordinary s with lz := ((List.range lz).map Nat.toUInt8).toArray } }
  let p : Distances := ⟨0,0,false⟩
  let mut calls := 0
  let mut stable := 0
  let mut changed := 0
  let mut cut := 0
  let mut adjusted := 0
  for n in [0,1,4,7,15,1007,1008,1009,2050] do
    let h : History := { bytes := ((List.range n).map fun i => (i+19).toUInt8).toArray }
    for d in [1,2,4,6,8,11,13,1008,1009,1010,2032,2033,2050,2051] do
      let (tag,bits) := p.inverse d
      for l in [0,1,3,4] do
        let raw := Br.oneCommand 65 ⟨l,4,false⟩ tag ++ low (p.bits tag) bits
        let wire := raw ++ [true,false]
        let some after := copy env (h.put (List.replicate l 65)) ⟨tag,d,4,0⟩ 541
          | throw <| IO.userError s!"copy {lz} {n} {d} {l}"
        let k := after.bytes.size-n
        if k != l+4 then adjusted := adjusted+1
        let original := compressed env h k wire
        let some result := coded env h k wire 0 | throw <| IO.userError s!"run {lz} {n} {d} {l} {k}"
        unless some result.forget == original && result.output == after && result.peak == min (n+l) d &&
            result.rest == [true,false] do throw <| IO.userError "measurement"
        let short := raw.dropLast
        unless (coded env h k short 0).isNone do throw <| IO.userError "truncation"
        cut := cut+1
        for w in [1,8,1008,2032,4080,65520,131056] do
          calls := calls+1
          let alt := compressed (resize env w) h k wire
          if result.peak ≤ w then
            stable := stable+1
            unless alt == original do throw <| IO.userError "transfer"
          else if alt != original then changed := changed+1
  IO.println s!"{lz},{calls},{stable},{changed},{cut},{adjusted}"

end BAuditStudy

def main : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  for n in [1,2,31,2048] do
    for r in [0,1,200] do BAuditStudy.attempt s n r
  IO.println "shared,transfers,stable,observed_change,cuts,adjusted_lengths"
  for m in [0,1,3,1024] do BAuditStudy.test s m
