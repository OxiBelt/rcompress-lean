import Checks.Common
open RCompress Wire

namespace Checks
open Zstd Zstd.Incremental

private def echo : Driver Bool BlockState where
  reader _ := (block 131072).filterMap fun b => some (true,b.payload)
  active _ := ⟨_,rfl⟩
  done := id

private def cutSkip (bytes : Bytes) : IO Unit := do
  let p := Skip.machine
  let reference := Skip.read bytes
  verify "skip length" (p.read bytes == reference)
  for i in [:min 12 (bytes.length+1)] do
    let (start,rest) := p.feed p.start (bytes.take i)
    let next := p.fromState start (rest ++ bytes.drop i)
    verify "skip restart" (next == reference)

def byteDriver : IO Unit := do
  let tail : Bytes := [199,45,97,254]
  let mut valid := 0
  for f in [:256] do
    let bytes := magic ++ [UInt8.ofNat f] ++ List.replicate 13 17 ++ tail
    let expected := readHeader bytes
    verify "opening fields" (opening.read bytes == expected.map (fun (h,r) => (some h,r)))
    if expected.isSome then valid := valid+1
    for i in [:19] do
      let (phase,rest) := opening.feed opening.start (bytes.take i)
      verify "header split" (opening.fromState phase (rest++bytes.drop i) == opening.read bytes)
  verify "descriptor count" (valid == 128)
  for n in [0,1,2,13,257,1024,65534] do
    let metaBytes := little 4 n ++ List.replicate n 200
    cutSkip (metaBytes++tail)
    cutSkip metaBytes.dropLast
    for tag in [0x184d2a50:0x184d2a60] do
      verify "skip magic" (opening.read (little 4 tag ++ metaBytes ++ tail) == some (none,tail))
  let maxLen := little 4 Skip.maximum
  let (.need (.inr count),[]) := Skip.machine.feed Skip.machine.start maxLen
    | throw <| IO.userError "max countdown"
  verify "32-bit payload count" (count.val == 4294967294)
  for i in [0,1,255,256,257,65792,65793,16843008,16843009,4311810303,4311810304] do
    let code := BitVec.ofNat 33 i
    verify "33-bit checkpoint" ((Skip.load code).isSome == (i < 4311810304) &&
      (Skip.load code).all (fun s => Skip.save s == code))
  for limit in [0,1,4096,131072,2^32] do
    for kind in [:4] do
      for size in [0,1,255,4096,131072,131073,2097151] do
        let bytes := little 3 (8*size+2*kind+1) ++ List.replicate (min 9 size) 42 ++ tail
        verify "block scan" ((block limit).read bytes == Block.read limit bytes)
  let payload := List.replicate 131072 (64 : UInt8)
  let raw := (Block.mk true 0 payload.length payload).bytes
  verify "full block" ((block 131072).read (raw++tail) == some (⟨true,0,131072,payload⟩,tail))
  let a := (Block.mk false 2 3 [0,9,45]).bytes
  let b := (Block.mk false 0 0 []).bytes
  let c := (Block.mk true 1 65 [99]).bytes
  let all := a++b++c
  for i in [:all.length+1] do
    for j in [i:all.length+1] do
      let parts := [[],all.take i,(all.drop i).take (j-i),[],all.drop j]
      verify "empty boundaries" (echo.packets (.fresh false) parts == some [0,9,45,99])
  let some (next,buf,r) := echo.pull (.fresh false) (b++a++c)
    | throw <| IO.userError "pull"
  verify "first release" (buf == [0,9,45] && r == c && echo.finish next r == some [99])
  verify "partial field" ((echo.finish (.fresh false) (a++c.dropLast)).isNone)
  IO.println "All descriptors, 16 skip magics, maximum countdown, full block and packet composition passed"

end Checks
