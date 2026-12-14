import RCompress.StudyBase
open RCompress Wire Brotli Uniform

namespace Trial
structure Vector where
  post : Nat
  direct : Nat
  window : Nat
  form : String
  size : Nat
  bits : Bits

def assignment (p d w : Nat) : List Vector :=
  let pars := Peak.params p d
  let flat := [6,7,8,9,10].map fun k =>
    Vector.mk p d w "flat" (2^k) (Run.Collapse.directHeader k)
  let singles := [1,pars.cutoff 31,pars.cutoff 31+1,pars.cutoff 63,pars.cutoff 63+1,pars.alphabet]
  flat ++ singles.eraseDups.map (fun n => ⟨p,d,w,"simple",n,leaf pars.alphabet (n-1)⟩)

def vectors :=
  let grid := (List.range 4).flatMap (fun p => (List.range 16).flatMap fun d => assignment p d 30)
  let boundary := ([10,24,30] : List Nat).flatMap fun w =>
    (List.range' 448 18).filterMap fun i =>
      if w = 30 ∧ (i = 459 ∨ i = 460) then none else
        some (Vector.mk 3 4 w "simple" (i+1) (leaf (Peak.params 3 4).alphabet i))
  grid ++ ([10,24,31,62].flatMap (fun w => assignment 3 15 w)) ++ boundary

def Vector.params (v : Vector) := Peak.params v.post v.direct

def Vector.stream (v : Vector) :=
  let control := List.replicate 3 false ++ low 2 v.post ++ low 4 v.direct ++ List.replicate 4 false
  let q := fillCommand 1
  pack (Window.wire ⟨v.window,true⟩ ++ finalHeader 1 ++ control ++
    leaf 256 65 ++ leaf 704 (tagOf q) ++ v.bits ++ tailOf q)

def Vector.key (v : Vector) := s!"p{v.post}-d{v.direct}-w{v.window}-{v.form}-{v.size}"

/-- Model the reference sweep separately from the arithmetic shortcut. -/
def approve (v : Vector) (bits : Nat) := Id.run do
  if v.window > 30 && bits == 31 then return false
  if v.form == "simple" then return decide (v.params.legalAt bits (v.size-1))
  for i in [:v.size] do
    if ¬ v.params.legalAt bits i then return false
  return true

def observe (x : Bool) : Option Bytes := if x then some [65] else none

def verify (s : Standard) (v : Vector) : IO (Bool × Bool) := do
  let xs := v.stream
  let wide := approve v 63
  let narrow := approve v 31
  let full := decode s.context (ordinary s) true 1 xs
  let small := Narrow.decode s.context (ordinary s) true 1 xs
  unless full == observe wide && small == observe narrow do
    throw <| IO.userError s!"profile {v.key} got {full} {small}"
  for bits in ([31,63] : List Nat) do
    let parser := Bounded.fused v.params bits 1
    let old := Bounded.original v.params bits 1
    let check := fun (g : Grammar (List Code)) => match g.run (v.bits ++ [false,true]) with
      | some ([c],[false,true]) => active c (v.size-1)
      | _ => false
    let want := decide (v.size ≤ v.params.cutoff bits)
    unless check parser == want && check old == want do
      throw <| IO.userError s!"different distance books {v.key} {bits}"
  return (wide,narrow)

def rows (dir : Option System.FilePath) : IO Unit := do
  let some s := standard | throw <| IO.userError "dictionary"
  if let some root := dir then IO.FS.createDirAll root
  IO.println "vector,postfix,directField,window,form,occupiedThrough,alphabet,cut63,cut31,full,narrow,bytes"
  for v in vectors do
    let (full,small) ← verify s v
    let p := v.params
    IO.println s!"{v.key},{v.post},{v.direct},{v.window},{v.form},{v.size-1},{p.alphabet},{p.cutoff 63},{p.cutoff 31},{full},{small},{v.stream.length}"
    if let some root := dir then
      IO.FS.writeBinFile (root / (v.key ++ ".br")) ⟨v.stream.toArray⟩

def oracle : IO Unit := do
  let some s := standard | throw <| IO.userError "dictionary"
  let mut observed := 0
  let mut trials := 0
  for post in [:4] do
    for direct in [:16] do
      for large in [false,true] do
        let p : Distances := ⟨post,direct*2^post,large⟩
        for bits in ([31,63] : List Nat) do
          let cap := p.cutoff bits
          for i in [:p.alphabet+1] do
            if decide (p.legalAt bits i) != decide (i < cap) then
              throw <| IO.userError s!"cutoff {repr p} {bits} {i}"
            observed := observed+1
  for v in vectors do
    let input := v.stream
    let prof := Narrow.profile
    let first := Resume.start s.context (ordinary s) true
    let want := observe (approve v 31)
    for cut in [:input.length+1] do
      let checkpoint := prof.feed 1 first (input.take cut)
      let result := prof.feed 1 checkpoint (input.drop cut)
      unless result.finish == want do throw <| IO.userError s!"split {v.key} {cut}"
      trials := trials+1
    unless Narrow.decode s.context (ordinary s) true 0 input == none do
      throw <| IO.userError "zero cap"
  IO.println s!"{observed} symbol tests, {vectors.length} profile fixtures, {trials} cuts"

def compare (file : String) : IO Unit := do
  let lines := (← IO.FS.lines file).toList.drop 1
  unless lines.length == vectors.length do throw <| IO.userError "profile count"
  let mut total := 0
  let mut full := 0
  let mut degree := 0
  let mut different := 0
  for (v,row) in vectors.zip lines do
    let [key,response] := row.splitOn "," | throw <| IO.userError "bad row"
    let answer := response == "true"
    let round := v.window ≤ 30 && v.size ≤ v.params.rounded 31
    unless v.key == key && (answer || response == "false") do throw <| IO.userError "label"
    if answer then total := total+1
    if answer != approve v 63 then full := full+1
    if answer != approve v 31 then degree := degree+1
    if answer != round then different := different+1
  IO.println s!"CLI accepts {total}, differences full {full}, narrow {degree}, whole bands {different}"

def classify (file cap : String) : IO Unit := do
  let some k := cap.toNat? | throw <| IO.userError "budget"
  let some s := standard | throw <| IO.userError "dictionary"
  let xs := (← IO.FS.readBinFile file).toList
  match Narrow.classify s.context (ordinary s) k xs with
  | .decoded out => IO.println s!"narrow, {out.length} bytes"
  | .outside out => IO.println s!"full only, {out.length} bytes"
  | .refused => IO.println "no full-profile decode within budget"

end Trial

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => Trial.oracle
  | ["--compare",file] => Trial.compare file
  | ["--classify",file,cap] => Trial.classify file cap
  | ["--profiles"] => Trial.rows none
  | ["--vectors",dir] => Trial.rows (some dir)
  | _ => throw <| IO.userError "CutoffStudy --oracle | --profiles | --vectors DIR | --compare CSV | --classify FILE LIMIT"
