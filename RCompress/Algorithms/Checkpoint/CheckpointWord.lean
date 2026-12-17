import RCompress.Algorithms.Checkpoint.SparseCheckpoint
import RCompress.Core.Bytes

namespace RCompress.LZ.Checkpoint
open Credit

def bits (n r : Nat) (ts : List Token) := 8*(addresses n r ts).length
def code (n r : Nat) (ts : List Token) (h : Bytes) :=
  Wire.value (Wire.unpack (key n r ts h))

def expandCode (n r : Nat) (ts : List Token) (i : Nat) :=
  rebuild n r ts (Wire.little (addresses n r ts).length i)

/-- Make a representative with the given full history length for each code. -/
def representative (n r : Nat) (ts : List Token) (i : Nat) :=
  let js := addresses n r ts
  (scatter js (Wire.little js.length i) (Array.replicate n 0)).toList.reverse

variable {p : Limits} {h x : Bytes} {ts : List Token} {n r i : Nat}

theorem sizeRep (n r : Nat) (ts : List Token) (i : Nat) :
    (representative n r ts i).length = n := by simp [representative,scatter_size]

theorem valueRep (ok : (Credit.bill ts).seed ≤ n) (small : i < 2^bits n r ts) :
    code n r ts (representative n r ts i) = i := by
  have fits (j : Nat) (used : j ∈ addresses n r ts) : j < (Array.replicate n (0 : UInt8)).size := by
    have bound := limit used
    rw [Array.size_replicate]
    unfold span at bound
    omega
  unfold bits at small
  rw [code,key,representative]
  rw [List.reverse_reverse,Array.toArray_toList,identity (distinct ..) fits (Wire.little_length ..),
    Wire.unpack_little,Wire.value_low small]

theorem codeSpace (n r : Nat) (ts : List Token) (h : Bytes) :
    code n r ts h < 2^bits n r ts := by
  have len := Wire.unpack_length (key n r ts h)
  rw [keySize] at len
  rw [bits,← len]
  exact Wire.value_bound _

theorem decodeCode (ok : Expands p h ts x) (r : Nat) :
    observe p r (expandCode h.length r ts (code h.length r ts h)) ts =
      some (x,retain r (h++x)) := by
  have len := Wire.unpack_length (key h.length r ts h)
  rw [keySize] at len
  rw [expandCode,code,Wire.little,← len,Wire.low_value,Wire.pack_unpack]
  exact restore ok r

end RCompress.LZ.Checkpoint
