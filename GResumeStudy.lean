import RCompress.Formats.Gzip.HeaderResumption

open RCompress Gzip Gzip.Resume.Narrow Wire Deflate

namespace GResumeStudy

def tests (i : Nat) (input raw : Bytes) : IO Nat := do
  let h := Experiments.OptionalHeaders.metadata i false
  let member := wrap h input raw
  let k := input.length
  let suffix : Bytes := [31,139,8]
  let legal := member++suffix
  let mut trials := 0
  for (xs,limit) in [(legal,k+3),(member,k-1),(member.modify 3 (· ||| 32),k),
      (member.modify (member.length-8) (· ^^^ 128),k),(member.dropLast,k)] do
    let ref := readMember limit xs
    if limit > k then
      unless ref == some (input,suffix) do throw <| IO.userError "reference"
    else
      unless ref.isNone do throw <| IO.userError "invalid member"
    for j in [:xs.length+1] do
      let parts := [xs.take j,[],xs.drop j]
      let value := run limit parts
      unless value.view == (Incremental.wrapper.run limit parts).view &&
          value.extract == ref.map (fun (v,s) => (v,limit-v.length,s)) do
        throw <| IO.userError "decoder"
      trials := trials+1
  return trials

structure Bill where
  size : Nat
  calls : Nat
  first : Nat
  ahead : Nat
  saves : Nat

def Bill.better (a b : Bill) : Bool :=
  let v := [a.calls,a.first,a.ahead,a.saves]
  let w := [b.calls,b.first,b.ahead,b.saves]
  v != w && (v.zip w).all fun (i,j) => i ≤ j

def replay (h : Header) (data msg : Bytes) (size : Nat) : IO Bill := do
  let suffix : Bytes := List.replicate 64 239
  let src := data.toArray ++ suffix.toArray
  let n := h.bytes.length
  let mut s := initial (msg.length+9)
  let mut out := #[]
  let mut first := 0
  let mut saves := 0
  for j in [:(src.size+size-1)/size] do
    let part := src.extract (j*size) ((j+1)*size)
    let seen := j*size+part.size
    let got := decoder.feed s part.toList
    match got with
    | .error _ => throw <| IO.userError "decode"
    | .more bs next =>
      if bs != [] && first == 0 then first := seen
      match next with
      | .header word credit =>
        unless seen < n && word.toNat < numbered.count && credit == msg.length+9 do
          throw <| IO.userError "suspension"
        saves := saves+1
      | .body _ => unless n ≤ seen do throw <| IO.userError "early"
      out := out ++ bs.toArray
      s := next
    | .done bs credit rest =>
      unless credit == 9 && out.toList++bs == msg && seen == data.length+rest.length &&
          rest == suffix.take rest.length && saves == (n-1)/size do
        throw <| IO.userError "remainder"
      return ⟨size,j+1,(if first == 0 then seen else first)-n,rest.length,saves⟩
  throw <| IO.userError "incomplete"

def report (i : Nat) (large : Bool) (encoding : String) (message raw : Bytes) : IO Unit := do
  let h := Experiments.OptionalHeaders.metadata i large
  let data := wrap h message raw
  let mut bills := #[]
  for size in [1,2,4,8,16,32,64,256,4096] do
    bills := bills.push (← replay h data message size)
  for p in bills do
    let keep := !bills.any (·.better p)
    IO.println s!"{i},{large},{h.bytes.length},{encoding},{raw.length},{p.size},{p.calls},{p.first},{p.ahead},{p.saves},{keep}"

end GResumeStudy

def main (args : List String) : IO Unit := do
  let msg := List.replicate 129 (65 : UInt8)
  let fixed := pack (fixedBlock true [.lit 65,.copy 1 128])
  let dyn := pack (denseBlock true [.lit 65,.copy 1 128])
  if args == ["--oracle"] then
    let mut trials := 0
    for i in [:32] do
      trials := trials+(← GResumeStudy.tests i msg fixed)
    IO.println s!"{trials} member splits"
    return
  IO.println "flags,large,header,mode,raw,packet,calls,first_after_header,unread,saves,frontier"
  for i in [:32] do
    for (name,body) in [("fixed",fixed),("dynamic",dyn),("stored",store msg)] do
      GResumeStudy.report i false name msg body
      if i == 31 then GResumeStudy.report i true name msg body
