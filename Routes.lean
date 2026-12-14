import RCompress.StudyBase

open RCompress Brotli Shared.Routing

def mkDict (i level : Nat) : Dictionary :=
  let count := if level = 0 then 0 else 2^level
  let bytes := (List.range count).flatMap fun j =>
    [UInt8.ofNat i,UInt8.ofNat j,UInt8.ofNat (i+j),UInt8.ofNat (255-i)]
  ⟨⟨[0,0,0,0,level],bytes.toArray⟩,#[⟨[],.identity,[]⟩]⟩

def group (name : String) (m : Nat) :=
  (List.range m).map fun i =>
    let level := match name with
      | "sparse" => if i%7 = 0 then 1 else 0
      | "skew" => if i = 0 then 7 else 1
      | "empty" => 0
      | _ => 1
    mkDict i level

def checkRoutes (ds : List Dictionary) (name : String) (print : Bool) :
    IO (Nat × Option (Nat × Nat × Nat × Nat)) := do
  let n := 4
  let m := ds.length
  let original := row n ds
  let mut checked := 0
  let mut slow := 0
  let mut fast := 0
  let mut mapped := 0
  let mut privateRows := 0
  let mut upper := 0
  let mut witness := none
  let mut choices := []
  for i in [:m] do
    let some d := ds[i]? | throw <| IO.userError "bad group"
    let order := d :: ds.eraseIdx i
    let pre := row n order
    let total := mass n order
    let queries := match name with
      | "preferred" => List.replicate 128 0
      | "last" => List.replicate 128 (total-1)
      | "mixed" => List.replicate 128 (if i = 5 then 8 else 0)
      | "invalid" => [total,total+1,2^63]
      | _ => List.range total ++ [total,total+1]
    let mut preferred := 0
    let mut translated := 0
    for word in queries do
      let base := linear n order word
      let x := focus n original i word
      let y := remap n original i word
      let z := seek n pre word 0 pre.size 6
      unless x.value == base.value && y.value == base.value && z.value == base.value &&
          x.reads ≤ 8 && y.reads ≤ 8 && z.reads ≤ 7 do
        throw <| IO.userError s!"route mismatch {name} {m} {i} {word}"
      if x.reads > y.reads && witness.isNone && word < total then
        witness := some (i,word,x.reads,y.reads)
      slow := slow+base.reads
      preferred := preferred+x.reads
      translated := translated+y.reads
      privateRows := privateRows+z.reads
      upper := max upper x.reads
      checked := checked+1
    fast := fast+preferred
    mapped := mapped+translated
    choices := (preferred,translated) :: choices
  let tuned := individual choices
  if print then
    let models : List Layout := [⟨"linear",0,slow⟩,⟨"focus",28*m,fast⟩,
      ⟨"translate",28*m,mapped⟩,⟨"tuned",29*m,tuned⟩,⟨"private",28*m*m,privateRows⟩]
    let front (b : Nat) :=
      String.intercalate "+" ((Layout.frontier ⟨1,1,b⟩ models).map Layout.label)
    IO.println s!"{name},{m},{checked},{slow},{fast},{mapped},{tuned},{privateRows},{upper},{front 1},{front 128}"
  return (checked,witness)

def main : IO Unit := do
  IO.println "trace,m,requests,linear,focus,translated,tuned,private_rows,max_focus,front_1,front_128"
  let mut total := 0
  let mut bad := none
  for m in [1:65] do
    let (count,w) ← checkRoutes (group "dense" m) "dense" ([4,8,16,32,64].contains m)
    if bad.isNone then bad := w.map (m,·)
    total := total+count
  let (count,_) ← checkRoutes (group "dense" 6) "mixed" true
  total := total+count
  for name in ["sparse","skew","empty","preferred","last","invalid"] do
    let (count,_) ← checkRoutes (group name 64) name true
    total := total+count
  IO.println s!"checked {total} routes, first focus regression {repr bad}"
