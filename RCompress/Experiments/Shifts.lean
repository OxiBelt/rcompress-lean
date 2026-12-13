import RCompress.Spec.LZ

namespace RCompress.Experiments.Shifts

def random (size : Nat) : Array UInt8 := Id.run do
  let mut x := 4021
  let mut out := #[]
  for _ in [:size] do
    x := 48271*x%2147483647
    out := out.push (UInt8.ofNat (x/127))
  return out

def generated (name : String) : Option Bytes :=
  let raw := (random 65536).toList
  match name with
  | "uniform" => some raw
  | "alphabets" => some (raw.zipIdx.map fun (b,i) => b%16 + UInt8.ofNat ((i/8192)*16))
  | "bursts" => some (raw.zipIdx.map fun (b,i) => if i/8192%2 == 0 then b else 0)
  | "repeated" => some ((raw.take 32768) ++ raw.take 32768)
  | _ => none

def cases := ["uniform","alphabets","bursts","repeated"]

end RCompress.Experiments.Shifts
