import RCompress.Spec.LZ

namespace RCompress.Brotli
def nibble (ch : Char) : Option Nat :=
  if ch.isDigit then some (ch.toNat-48)
  else if 'a' ≤ ch ∧ ch ≤ 'f' then some (ch.toNat-87)
  else if 'A' ≤ ch ∧ ch ≤ 'F' then some (ch.toNat-55)
  else none

def hexPair (a b : Char) : Option UInt8 := do
  let x ← nibble a
  let y ← nibble b
  return UInt8.ofNat (16*x+y)

def unhex (s : String) : Option (Array UInt8) := do
  let mut data := #[]
  let mut high := none
  for ch in s.toList do
    unless ch.isWhitespace do
      match high with
      | none => high := some ch
      | some a =>
        data := data.push (← hexPair a ch)
        high := none
  if high.isSome then none else some data

end RCompress.Brotli
