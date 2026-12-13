import RCompress.Cost.RunTight

open RCompress Wire Online
open RCompress.Zstd.FSE.Fields

namespace SweepStudy

/-- All valid cuts in the two-action language. A full step is
    available exactly when the retained field and the rest of the
    stream after eight one bits have the same buffered prefix. -/
def options (phase : Nat) (bits : Bits) : Nat → List (Nat × Nat)
  | 0 => []
  | fuel+1 =>
    if bits.take 2 != [true,true] then [(1,0)]
    else
      let pair := (options ((phase+6)%8) (bits.drop 2) fuel).map fun (p,b) => (p+1,b)
      if bits.take 8 == List.replicate 8 true && phase+8 ≤ bits.length &&
          bits.take phase == (bits.drop 8).take phase then
        pair ++ ((options phase (bits.drop 8) fuel).map fun (p,b) => (p,b+1))
      else pair

def make (n : Fin 8) (bits : Bits) : FieldCursor :=
  let h := bits.take n
  ⟨Reservoir.ofBits h,pack (bits.drop n),Reservoir.ofBits_valid _,
    by change (bits.take n).length ≤ 7;rw [List.length_take];omega⟩

def shorter (a b : Online.Bound) := a.numerator*b.denominator ≤ b.numerator*a.denominator

def policies : IO Unit := do
  let mut trials := 0
  for a in [1:7] do
    for d in [1:13] do
      let t := threshold a d
      let best := rate a d t
      unless best.numerator < 2*best.denominator do throw <| IO.userError "competitive bound"
      for mask in [:2^(2*a)] do
        let mut picked := 0
        let mut worse := false
        for n in [1:2*a+1] do
          if mask.testBit (n-1) then picked := picked+1
          let paid := (n-picked)*d + (if picked == 0 then 0 else a)
          let target := min (d*n) a
          if best.numerator*target ≤ paid*best.denominator then worse := true
          unless excess a d t n * best.denominator ≤ target*best.numerator do
            throw <| IO.userError "threshold"
        unless worse do throw <| IO.userError "policy beats minimax"
        trials := trials+1
  IO.println s!"{trials} deterministic policy prefixes"

def oracle : IO Unit := do
  let mut examples := 0
  let mut branches := 0
  let mut weighted := 0
  for phase in List.finRange 8 do
    for n in [:16] do
      for digit in [:3] do
        let input := List.replicate (2*n) true ++ low 2 digit ++ [true,false,true,true,false,true,true]
        let c := make phase input
        let paths := options phase c.stream (n+2)
        let cap := potential c
        let all := paths.eraseDups
        unless all.length == cap+1 &&
            all.all (fun (p,b) => p+4*b == n+1 && b ≤ cap) &&
            all.any (fun (p,b) => p+b == (count c).iterations) do
          throw <| IO.userError "mixes"
        let expected := (scalar 0 c).map (fun (v,t) => (v,t.stream))
        unless expected.map Prod.fst == some (3*n+digit) do throw <| IO.userError "count"
        for wait in [:cap+2] do
          unless (delay (4*wait) 0 c).map (fun (v,t) => (v,t.stream)) == expected &&
              (tally (4*wait) c).full == cap-wait do throw <| IO.userError "delay"
        for setup in [0,1,5,9,14] do
          for pair in [1,2] do
            for byte in [0,1,3,4,7,10] do
              let q := Rates.mk setup pair byte
              let minimum := (paths.map fun (x,y) => q.price x y).min?.getD 0
              unless minimum == offline q c &&
                  (adaptive q 0 c).map (fun (v,t) => (v,t.stream)) == expected do
                throw <| IO.userError "price"
              weighted := weighted+1
        branches := branches+paths.length
        examples := examples+1
  IO.println s!"{examples} runs, {branches} paths, {weighted} price checks"
  policies

def report : IO Unit := do
  IO.println "setup,pair,byte,fullGroups,threshold,worstNum,worstDen,offline,scalar,sweep,delayed,scalarFront,sweepFront,delayedFront"
  for pair in [1,3] do
    for byte in [1,3] do
      for a in [1,3,5,11,16,31] do
        let q := Rates.mk a pair byte
        let d := 4*pair-byte
        let t := threshold a d
        let limit := rate a d t
        for n in [0,1,2,3,4,8,16,32,64] do
          let c := witness n
          let price := fun k => charge q k c
          let single := price n
          let sweep := price 0
          let online := price t
          let opt := offline q c
          unless online ≤ 2*opt && opt == min single sweep do throw <| IO.userError "bill"
          IO.println s!"{a},{pair},{byte},{n},{t},{limit.numerator},{limit.denominator},{opt},{single},{sweep},{online},{single==opt},{sweep==opt},{online==opt}"

end SweepStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => SweepStudy.oracle
  | ["--report"] => SweepStudy.report
  | _ => throw <| IO.userError "SweepStudy --oracle | --report"
