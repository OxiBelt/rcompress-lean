import RCompress.Formats.Deflate.Coupled.NibbleSuffix

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

/-- Tail recursion over input octets. The first nibble may be the end
    marker even with a zero output allowance. -/
def scanInto (a : Window) (k : Nat) (out : Array UInt8) :
    Bytes → Option (Array UInt8 × Bytes)
  | [] => none
  | u::us =>
    if first u = 15 then some (out,us)
    else if second u = 15 then
      if k = 0 then none else some (out.push (restore a (first u)),us)
    else if k < 2 then none
    else scanInto a (k-2) ((out.push (restore a (first u))).push (restore a (second u))) us

def scan (a : Window) (k : Nat) (bs : Bytes) :=
  (scanInto a k #[] bs).map (fun (out,rest) => (out.toList,rest))

def inspected (k : Nat) : Bytes → Nat
  | [] => 0
  | u::us => if first u = 15 ∨ second u = 15 ∨ k < 2 then 1 else 1+inspected (k-2) us

theorem work (k : Nat) (bs : Bytes) :
    inspected k bs ≤ min bs.length (k/2+1) := by
  induction bs generalizing k with
  | nil => simp [inspected]
  | cons u us ih =>
    have := ih (k-2)
    rw [inspected,List.length_cons]
    split <;> omega

theorem space {a : Window} {k : Nat} {out dst : Array UInt8} {bs rest : Bytes}
    (h : scanInto a k out bs = some (dst,rest)) :
    out.size ≤ dst.size ∧ dst.size ≤ out.size+k ∧
    inspected k bs = (dst.size-out.size)/2+1 ∧ bs.length = inspected k bs+rest.length := by
  induction bs generalizing k out with
  | nil => contradiction
  | cons u us ih =>
    rw [scanInto] at h
    rw [inspected,List.length_cons]
    split at h
    next stop =>
      cases h
      rw [ite_eq_left (Or.inl stop)]
      omega
    next no =>
      split at h
      next last =>
        split at h
        · contradiction
        · cases h
          rw [ite_eq_left (Or.inr (.inl last)),Array.size_push]
          omega
      next more =>
        split at h
        · contradiction
        next enough =>
          obtain ⟨lo,hi,steps,rem⟩ := ih h
          rw [ite_eq_right (by omega)]
          simp only [Array.size_push] at lo hi steps
          omega

end RCompress.Deflate.Coupled.Nibble
