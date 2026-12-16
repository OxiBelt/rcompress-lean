import RCompress.Algorithms.Waves.PlainIssues

open RCompress LZ LZ.Wave Direct

def main : IO Unit := do
  IO.println "width,n,plain,backward,plain_rounds"
  for w in [1,2,3,4,8,16] do
    for n in [0,1,2,3,4,5,7,8,9,16,31,32,63] do
      let v := List.replicate n (7 : UInt8)
      let back := if n = 0 then [] else Op.byte 7 :: List.replicate (n-1) (.back 1)
      let raw := Immediate.ops v
      let one := Direct.plan w raw
      let two := Direct.plan w back
      unless one.length == (n+w-1)/w && one.length ≤ two.length &&
          perform [mode w] [] raw two == some v &&
          perform [mode w] [] raw one == some v do throw <| IO.userError "issues"
      IO.println s!"{w},{n},{one.length},{two.length},{rounds w n}"
