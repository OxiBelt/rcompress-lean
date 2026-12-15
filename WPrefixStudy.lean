import RCompress.Algorithms.Waves.WavePrefix

open RCompress RCompress.LZ LZ.Wave
namespace WPrefixStudy

def inputs : Nat → List (List Op)
  | 0 => [[]]
  | n+1 =>
    let all := inputs n
    [Op.byte 7,.back 1,.back 3].flatMap fun x => all.map (x::·)

def clip (n : Nat) : List RCompress.LZ.Wave.Task → List RCompress.LZ.Wave.Task
  | [] => []
  | a::rest =>
    if n == 0 then [] else {a with lanes := min n a.lanes} :: clip (n-a.lanes) rest

def test (n : Nat) : IO Unit := do
  let menu : List Mode := [⟨2,0⟩,⟨4,1⟩,⟨5,3⟩]
  let mut plans := 0
  let mut expanded := 0
  let mut deleted := 0
  let mut tied := 0
  let mut saved := 0
  for xs in inputs n do
    let h : Bytes := [1,2,3]
    let output := execute h xs
    for plan in allPlans menu xs do
      let some a := plan.getLast? | continue
      let i := earliest xs a.mode n
      let pre := clip i plan.dropLast
      let moved := pre ++ [{a with lanes := n-i}]
      unless i ≤ n-a.lanes && perform menu h xs moved == output &&
          pre.length ≤ plan.dropLast.length do throw <| IO.userError "relocation"
      for fee in [(fun _ => 1),(fun m => m.stages),(fun m => m.width+2*m.stages)] do
        unless bill fee moved ≤ bill fee plan do throw <| IO.userError "charge"
      plans := plans+1
      if i < n-a.lanes then expanded := expanded+1
      if moved.length < plan.length then deleted := deleted+1 else tied := tied+1
      saved := saved+(plan.length-moved.length)
  IO.println s!"{n},{plans},{expanded},{deleted},{tied},{saved}"

end WPrefixStudy

def main : IO Unit := do
  IO.println "bytes,schedules,longer_last,fewer_issues,same_count,removed"
  for n in [1:6] do WPrefixStudy.test n
