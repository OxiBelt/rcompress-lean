import Checks.Common

namespace Checks
open RCompress Deflate Deflate.Split LZ

def twoChoices : Factory where
  options _ xs :=
    let f := Piece.fixed (xs.map Token.lit)
    if xs.length ≤ 65535 then [.plain xs,f] else [f]
  nonempty := by intros;dsimp only;split <;> simp
  cap := 2
  bound := by intros;dsimp only;split <;> simp
  ok := by
    intro h xs p mem
    dsimp only at mem
    split at mem
    next small =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨rfl,small⟩
      · exact literals ..
    next =>
      rw [List.mem_singleton] at mem
      subst p;exact literals ..

def checkChart (f : Factory) (xs : Bytes) (width span : Nat) (all : Bool) : IO Nat := do
  let a := Cut.grid width [] xs
  let g := Split.graph f a span
  let best := Cut.solve g a.stop
  let oracle := Cut.enumerate g a.stop a.stop
  let some n := (oracle.map Cut.Label.cost).min? | throw <| IO.userError "empty cut oracle"
  verify "cut optimum" (best.cost == n && oracle.length > 0 &&
    best.rev.length ≤ a.stop && (wire best).length == (n+7)/8)
  verify "optimal block round trip" (inflate xs.length (wire best) == some xs)
  if all then
    for q in oracle do
      let data := wire q
      verify "cut oracle path" (data.length == (q.cost+7)/8 && data.length ≥ (wire best).length &&
        inflate xs.length data == some xs)
  return oracle.length

def partitions : IO Unit := do
  let mut total := 0
  for input in Experiments.boundedWords 6 do
    let xs := input.flatMap fun b => List.replicate 31 (if b == 1 then (144 : UInt8) else 42)
    for span in [1,2,6] do
      total := total + (← checkChart twoChoices xs 31 span false)
  let make := learned 16 4 [.strict]
  let all ← checkChart (family make) [1,2,3,1,2,3,1,2,3,1,2,3] 3 4 true
  for mid in [Piece.plain Trap.mid,Trap.literal Trap.mid] do
    let output := serialize (Trap.option mid)
    verify "phase inversion" (inflate 42 output == some Trap.input)
  for extra in [:8] do
    let xs := List.replicate extra (147 : UInt8)
    let mix := serialize [Trap.literal xs,.plain [0,1,2,3],.fixed [.copy 4 4]]
    verify "stored phase and carried history" (inflate (extra+8) mix == some (xs++[0,1,2,3,0,1,2,3]))
  for xs in [[],[1],List.replicate 65 0,Trap.input] do
    let mut ceiling := (Reprice.compress 16 4 [.strict] [] xs).length
    for span in [0,1,2,4] do
      let bytes := Split.compress make 11 span [] xs
      verify "larger cut set" (bytes.length ≤ ceiling && inflate xs.length bytes == some xs)
      ceiling := bytes.length
    let preset := some ([0,1,2,1,2,3] : Bytes)
    verify "split gzip" (Gzip.decode xs.length (Split.gzip make 17 2 xs) == some xs)
    verify "split zlib" (Zlib.decode preset xs.length (Split.zlib make 17 2 preset xs) == some xs)
  IO.println s!"phase-aware partitions, {total} literal/stored paths and {all} three-way streams passed"

end Checks
