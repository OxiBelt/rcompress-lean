import RCompress.Cost.RawCharge
import RCompress.Algorithms.ExactPadding

namespace RCompress.Container.Access.Prefix
open Wire

def copy (isRaw : Bool) (n : Nat) : Bytes :=
  if isRaw then Pad.field 9 (2+n)++[1,0]
  else Pad.field 9 11++[1,2]++Pad.field 9 n

def wire (isRaw : Bool) (n : Nat) :=
  let v := copy isRaw n
  Pad.field 9 5++Pad.field 9 v.length++v

def row (isRaw : Bool) (n : Nat) : Row :=
  if isRaw then ⟨5,⟨.metadata,.raw⟩,16,n⟩
  else ⟨5,⟨.metadata,.br n⟩,25,0⟩

theorem cost (isRaw : Bool) (n : Nat) : (row isRaw n).charge = n := by
  cases isRaw <;> rfl

theorem interpreted (b : Bool) (n : Nat)
    (ok : n = 0 ∨ n = 2^56) : Item (row b n) (wire b n) := by
  refine ⟨⟨5,copy b n⟩,ByteGrammar.all_iff.mp ?_,?_⟩ <;>
    rcases ok with rfl|rfl <;> cases b <;> decide +kernel

def common (isRaw : Bool) := if isRaw then 26 else 37

theorem pair (b : Bool) :
    (wire b 0).length = (wire b (2^56)).length ∧
    (wire b 0).take (common b) = (wire b (2^56)).take (common b) := by
  cases b <;> decide +kernel

end RCompress.Container.Access.Prefix
