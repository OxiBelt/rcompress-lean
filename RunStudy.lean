import RCompress.StudyBase

/-! Exact width-run oracles independent of the capacity formula, pooled
    representation, inverse numeral and three-candidate optimizer. -/

open RCompress Brotli Run Wire

namespace Trial

def alphabet : List Op :=
  (List.range 18).flatMap fun s =>
    (List.range (2^(extraBits s))).map (Op.mk s)

/-- Traverse all command scripts, including noncanonical mixtures. -/
def scripts (w : Nat) (r : Repetition) (n : Nat) : List (List Op) :=
  if n = 0 then [[]] else
  alphabet.flatMap fun a =>
    let t := a.effect r
    if _h : 0 < t.count ∧ t.count ≤ n ∧ t.width = w then
      (scripts w t.next (n-t.count)).map (a :: ·)
    else []
termination_by n
decreasing_by simp only [t] at *; omega

def least (xs : List Nat) : Option Nat := xs.min?

def brute (p : Prices) (cases : List (List Op)) :=
  least <| cases.filterMap fun script =>
    if script.all fun a => (p a.symbol).isSome then some (charge p script)
    else none

def pool : List (Option Nat) := none :: (List.range 6).map some

def unitCost (w : Nat) (p q : Option Nat) : Prices :=
  fun i => if i = w then p else if i = tag w then q else none

def validate (w n : Nat) (p : Prices) (want : Option Nat) : IO Unit := do
  let actual := pick p 8 w n
  unless actual.map (charge p) == want do
    throw <| IO.userError s!"cost mismatch {w} {n} {repr (rates p w)} {repr want} {repr actual}"
  let some seq := actual | return
  let mut r : Repetition := {}
  let mut total := 0
  for a in seq do
    let t := a.effect r
    unless t.width == w && a.extra < 2^(extraBits a.symbol) && (p a.symbol).isSome do
      throw <| IO.userError s!"letter mismatch {repr a}"
    total := total+t.count
    r := t.next
  unless total == n do throw <| IO.userError s!"expansion {total} vs {n}"

/-- Explore the actual forward repeat transitions from the parser.
    Count strictly increases, so fuel equal to the output cap suffices. -/
def spans (w limit : Nat) (r : Repetition) (depth : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | fuel+1 =>
    (List.range (2^(extraBits (tag w)))).flatMap fun x =>
      let t := extend r (tag w) x
      if t.next.amount ≤ limit then
        (t.next.amount,depth+1) :: spans w limit t.next (depth+1) fuel
      else []

def relax (best : Option Nat) (rest : Option Nat) (extra : Nat) : Option Nat :=
  match rest with
  | none => best
  | some tail => some (min (best.getD (tail+extra)) (tail+extra))

/-- Unrestricted unbounded knapsack over literal and whole-chain choices.
    Adjacent chains are allowed here, relaxing the grammar. -/
def oracle (limit : Nat) (edges : List (Nat × Nat)) (p : Rates) :=
  Id.run do
    let mut out : Array (Option Nat) := #[some 0]
    for n in [1:limit+1] do
      let mut v := p.direct.bind fun a => (out[n-1]!).map (·+a)
      if let some b := p.chain then
        for (len,k) in edges do
          if len ≤ n then v := relax v out[n-len]! (k*b)
      out := out.push v
    return out

def expected (n w : Nat) (p : Rates) (table : Array (Option Nat)) : Option Nat :=
  if w = 0 ∨ w = 8 then table[n]!
  else p.direct.bind fun a => table[n-1]!.map (· + a)

def check : IO Unit := do
  let mut total := 0
  let mut small := 0
  let mut full := 0
  for w in [0,8,3] do
    for n in [1:14] do
      let all := scripts w {} n
      total := total + all.length
      for p in pool do
        for q in pool do
          let f := unitCost w p q
          validate w n f (brute f all)
          small := small+1
    let edges := spans w 1128 {} 0 1128
    unless (edges.map Prod.fst).mergeSort == (List.range 1129).drop 3 do
      throw <| IO.userError "forward numeral coverage"
    for p in pool do
      for q in pool do
        let f := unitCost w p q
        let prices := rates f w
        let table := oracle 1128 edges prices
        for n in [1:1129] do
          validate w n f (expected n w prices table)
          full := full+1
  IO.println s!"{total} scripts, {small} exhaustive prices, {full} full-size prices"

/-- Regret against always filling the repeatable suffix with a chain
    when both symbols are present at positive depths. -/
def grid : IO Unit := do
  IO.println "width,direct,chain,fullChoices,cornerChoices,strictMisses,regret,worst,witness"
  for w in [0,8,3] do
    for a in [1:6] do
      for b in [1:6] do
        let p := rates (unitCost w (some a) (some b)) w
        let mut tested := 0
        let mut work := 0
        let mut misses := 0
        let mut regret := 0
        let mut worst := 0
        let mut witness := 0
        for n in [1:1129] do
          let last := budget 8 w n
          let pay := fun k => p.pay (directCount 8 w n k) k
          let some chosen := best (radix (tag w)) n (minimum 8 w) p
            | throw <| IO.userError "missing schedule"
          let loss := pay last - pay chosen
          tested := tested + last + 1
          work := work + (options (radix (tag w)) n (minimum 8 w)).eraseDups.length
          if loss > 0 then
            misses := misses+1
            regret := regret+loss
          if loss > worst then
            worst := loss
            witness := n
        IO.println s!"{w},{a},{b+extraBits (tag w)},{tested},{work},{misses},{regret},{worst},{witness}"

def input : Bytes := (List.range 256).map UInt8.ofNat

def body (l : Bits) : Bytes :=
  let cmd := Uniform.fillCommand 256
  pack (false :: (Uniform.finalHeader 256 ++ Uniform.controls false ++ l ++
    Uniform.leaf 704 (tagOf cmd) ++ Uniform.leaf 64 0 ++ tailOf cmd ++
    (List.range 256).flatMap (high 8)))

def vector : String → Option Bytes
  | "source" => some input
  | "old" => some (body uniformHeader)
  | "direct" => some (body FlatBook.directHeader)
  | "best" => some (body FlatBook.optimalHeader)
  | _ => none

end Trial

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => Trial.check
  | ["--grid"] => Trial.grid
  | ["--vector",mode] =>
    let some bytes := Trial.vector mode | throw <| IO.userError "unknown vector"
    (← IO.getStdout).write ⟨bytes.toArray⟩
  | _ => throw <| IO.userError "RunStudy --oracle | --grid | --vector source|old|direct|best"
