import Checks.Common

namespace Checks
open RCompress Wire Zlib Opening Opening.Direct

def zlibStates : IO Unit := do
  let dict := Experiments.Wrappers.dictionary
  let id := big 4 (Adler.checksum dict)
  let given := Opening.scanner (some dict)
  let off := Opening.scanner none
  let packed := packedFlags (some id)
  let strategies := [Method.arithmetic,.split,.smallTable,.fullTable].map fun m => fast m (some id)
  let tail : Bytes := [19,21,99]
  let mut valid := 0
  let mut plain := 0
  let mut changes := 0
  for cm in [:256] do
    for fl in [:256] do
      let flag := UInt8.ofNat fl
      let lead := UInt8.ofNat cm
      let bytes := [lead,flag] ++ id ++ tail
      let expected := given.read bytes
      let bare := off.read bytes
      verify "all CMF and FLG" (packed.read bytes == expected && Bare.scanner.read bytes == bare &&
        strategies.all (fun p => p.read bytes == expected))
      if bare.isSome then plain := plain+1
      if let some (settings,_) := expected then
        valid := valid+1
        if settings.preset then
          for i in [:4] do
            for v in [:256] do
              let probe := [lead,flag] ++ id.set i (UInt8.ofNat v) ++ tail
              verify "identifier position" (packed.read probe == given.read probe &&
                (packed.read probe).isSome == (id[i]? == some (UInt8.ofNat v)))
              changes := changes+1
  verify "legal header counts" (valid == 66 && plain == 32 && changes == 34816)
  for k in [:64] do
    let code := BitVec.ofNat 6 k
    let small := recover code
    verify "six bits" (small.isSome == (k < 41) && small.all (fun s => checkpoint s == code))
    let four := BitVec.ofNat 4 k
    let no := Bare.recover four
    verify "four bits" (no.isSome == (k%16 < 9) && no.all (fun s => Bare.checkpoint s == four))
  for value in [0,255,42] do
    let key : Bytes := List.replicate 4 value
    let machine := reader (some key)
    let phases := (List.range 41).map numbering.unrank
    for state in phases do
      let head := Direct.prior key state
      let next := Direct.continuation key state
      verify "reachable states" (machine.feed machine.start head == (.need state,[]) &&
        machine.read (head++next) == some (signal state,[]))
      for other in phases do
        if state != other then
          verify "distinguishable" ([next,Direct.continuation key other].any fun test =>
            machine.fromState (.need state) test != machine.fromState (.need other) test)
  IO.println s!"65536 header pairs in both modes, {changes} identifier trials and distinct zlib states passed"

end Checks
