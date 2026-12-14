import RCompress.Cost.PriceLarge
import Std.Data.HashSet.Basic

open RCompress Wire Brotli Bridge
namespace BRankStudy
open Spectrum

def insert (last : Bool) (n : Nat) : Option Row := do
  let q := Uniform.fillCommand n
  let (p,[]) ← (scan false).run (Uniform.triple false 0 q 0)
    | none
  return ⟨Shared.Split.headerBits last n,.coded p (tailOf q)⟩

def specimen (i : Nat) : Option (List Row × Nat) := do
  let q := i/3
  match i%3 with
  | 2 => return (if q == 0 then [skip true] else delayed q,0)
  | 1 => return if q == 0 then ([ending],0) else (single::delayed (q-4),1)
  | _ =>
    if q == 9 then return ([← insert true 18],18)
    if q == 10 then return ([← insert false 34,skip true],34)
    return ((← insert false 66)::delayed (q-10),66)

def run (dir : System.FilePath) (s : Standard) (n : Nat) : IO Unit := do
  let t := s.context
  let d := Brotli.ordinary s
  let mut observed : Std.HashSet (List Nat) := {}
  for j in [:classes n] do
    let i := unrank n j
    let some (rs,size) := specimen i | throw <| IO.userError "tree"
    unless tag rs == i && encode n rs == j do throw <| IO.userError "key"
    let out := List.replicate size (0 : UInt8)
    let mut lengths := #[]
    for num in [10:25] do
      let w := Window.mk num false
      let file := serialize w rs
      let some p := parse t d false size file | throw <| IO.userError "source"
      unless p.history.bytes.toList == out && tag p.rows == i && p.demand == 0 &&
          answer i w.wire.length == file.length do throw <| IO.userError "quote"
      lengths := lengths.push file.length
      if num == 16 then
        unless file.length ≤ n do throw <| IO.userError "bound"
        IO.FS.writeBinFile (dir / s!"base-{j}.br") ⟨file.toArray⟩
        IO.FS.writeBinFile (dir / s!"base-{j}.bin") ⟨out.toArray⟩
    observed := observed.insert lengths.toList
    IO.println s!"{j},{i},{suffixPrice false rs},{size},{lengths[6]!},{lengths[8]!},{lengths[0]!}"
  unless observed.size == classes n do throw <| IO.userError "collision"
  for j in [:n-1] do
    let rs := exampleFor j
    let xs := serialize ⟨25,true⟩ rs
    unless xs.length == j+2 && decode t d true 0 xs == some [] do throw <| IO.userError "large"
    IO.FS.writeBinFile (dir / s!"large-{j}.br") ⟨xs.toArray⟩
    IO.FS.writeBinFile (dir / s!"large-{j}.bin") ByteArray.empty

def counts : IO Unit := do
  IO.println "budget,ordinary,extended"
  for b in [1:257] do
    let ids := (List.range (3*b)).filter (fun i => decide (observable i))
    unless ids.length == classes b && ids.all (fun i =>
        rank b i < ids.length && unrank b (rank b i) == i) do
      throw <| IO.userError "rank census"
    IO.println s!"{b},{ids.length},{b-1}"

end BRankStudy

def main (args : List String) : IO Unit := do
  if args.isEmpty then return ← BRankStudy.counts
  let [dir] := args | throw <| IO.userError "output directory"
  let some std := Brotli.standard | throw <| IO.userError "standard"
  IO.FS.createDirAll dir
  IO.println "key,class,suffix,output,one_bit,four_bits,seven_bits"
  BRankStudy.run dir std 64
