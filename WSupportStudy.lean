import RCompress.Algorithms.Waves.LiteralSupport

open RCompress LZ Wave.Alphabet

namespace WSupportStudy

def paths : Nat → List (List Token)
  | 0 => [[]]
  | n+1 => (paths n).flatMap fun ts =>
    [Token.lit 0,.lit 1,.copy 1 3,.copy 2 4,.copy 3 3].map (·::ts)

end WSupportStudy

def main : IO Unit := do
  IO.println "preset,tokens,candidates,decoded,overlap,without_history_misses,tone_misses"
  for (h,k) in ([[],[0],[0,1]] : List Bytes).zipIdx do
    for n in [:6] do
      let ts := WSupportStudy.paths n
      let mut good := 0
      let mut overlap := 0
      let mut missed := 0
      let mut tones := 0
      for path in ts do
        let some v := decode ⟨3,3,8⟩ h path | continue
        let pool := literals path
        good := good+1
        if path.any (fun t => match t with
          | .lit _ => false
          | .copy d l => decide (d < l)) then overlap := overlap+1
        unless pool.length ≤ v.length && pool.all v.contains &&
            v.all (h++pool).contains do throw <| IO.userError "support"
        if !v.all pool.contains then missed := missed+1
        if single v != single pool then tones := tones+1
      unless k > 0 || (missed == 0 && tones == 0) do throw <| IO.userError "closed"
      IO.println s!"{k},{n},{ts.length},{good},{overlap},{missed},{tones}"
