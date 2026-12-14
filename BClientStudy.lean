import RCompress.Formats.Brotli.ClientSource

open RCompress Brotli Retention Resize Common

namespace BClientStudy

def traces (w d : Nat) : List (List Site) :=
  let shared := Site.mk w (w + d/2)
  let early := Site.mk (w-1) (w+d+1)
  let late (t : Nat) := Site.mk (w+t) (w+d+1)
  [[],[shared],[early],[early,late 100],[⟨w+1,w+1⟩,late d]] ++
    ([1,1023,1024,1025,d/2,d,d+1].flatMap fun t =>
      [[late t],[late t,late (t+1)],[shared,late t]])

def brute (i cap d c : Nat) (xs : List Site) : Option Nat :=
  if d < c then none else (List.range' 10 (cap-9)).find? fun j =>
    xs.all fun s => decide (address d (size i) s = address (d-c) (size j) s)

def check (i cap d : Nat) : IO Unit := do
  let inputs := traces (size i) d
  let mut yes := 0
  let mut interior := 0
  let mut special := 0
  let mut wrong := 0
  for ss in inputs do
    let x := Client.source i cap d ss
    let test := x.test d
    for c in [:d+2] do
      let expected := brute i cap d c ss
      let answer := if test.admit c then some (x.choose c) else none
      unless expected == answer do throw <| IO.userError s!"{repr x} {c} {repr ss}"
      if answer.isSome then
        yes := yes+1
        if c > 0 && c < test.cap then interior := interior+1
        if c > 0 && c == test.cap && !(test.interior.accepts c) then special := special+1
      let naive := c == 0 || (c ≤ test.cap && test.interior.accepts c)
      if naive != expected.isSome then wrong := wrong+1
  unless special == wrong do throw <| IO.userError "edge"
  IO.println s!"{i},{cap},{d},{inputs.length*(d+2)},{yes},{interior},{special}"

end BClientStudy

def main : IO Unit := do
  IO.println "old,cap,length,queries,accepted,interior,exceptional"
  for i in [10,11,12,14] do
    for top in [14,24] do
      for d in [0,16,1023,1024,1025,2048,3072,4096] do
        BClientStudy.check i top d
