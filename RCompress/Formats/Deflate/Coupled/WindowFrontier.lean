import RCompress.Formats.Deflate.Coupled.WindowEncoder

import RCompress.Formats.Deflate.Encode

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

def fixed (xs : Bytes) := pack (fixedBlock true (xs.map Token.lit))
def expensive (xs : Bytes) := xs.countP (fun x => decide (144 ≤ x.toNat))
def fixedBytes (xs : Bytes) := xs.length+(17+expensive xs)/8

theorem fixedBody (xs : Bytes) :
    (body fixedLL fixedD (xs.map Token.lit)).length = 7+8*xs.length+expensive xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (fixedWord x.toNat ++ body fixedLL fixedD (xs.map Token.lit)).length = _
    rw [List.length_append,ih,List.length_cons,fixedWord,high_length,symbolWidth]
    have lim := x.toNat_lt
    simp only [expensive,List.countP_cons,decide_eq_true_eq]
    split <;> first | omega | (split <;> omega)

theorem fixedLen (xs : Bytes) : (fixed xs).length = fixedBytes xs := by
  simp only [fixed,pack_length,fixedBlock,List.length_cons,fixedBody,fixedBytes]
  omega

theorem fixedValid (xs : Bytes) : Stream .complete 32768 [] xs (fixed xs) :=
  (StreamBits.last (fixed_block (literals limits [] xs) .complete true 0)).pack

theorem crossing (a : Window) (xs : Bytes) :
    (xs.length ≤ 14 → (fixed xs).length < (store a xs).size) ∧
    (23 ≤ xs.length → (store a xs).size ≤ (fixed xs).length) ∧
    (25 ≤ xs.length → (store a xs).size < (fixed xs).length) ∧
    (19 ≤ xs.length → (store a xs).size < (Deflate.store xs).length) := by
  rw [fixedLen,fixedBytes,(allocation _ _).1,Deflate.store_size]
  have := span a
  have le : expensive xs ≤ xs.length := List.countP_le_length
  omega

def suggested (xs : Bytes) := (choose xs).map (fun a => (tier a).bytes+xs.length/2+1)

theorem sharp :
    suggested (List.replicate 15 241) = some 19 ∧ fixedBytes (List.replicate 15 241) = 19 ∧
    suggested (List.replicate 22 48) = some 25 ∧ fixedBytes (List.replicate 22 48) = 24 ∧
    suggested (List.replicate 24 48) = some 26 ∧ fixedBytes (List.replicate 24 48) = 26 ∧
    suggested (List.replicate 18 48) = some 23 := by decide +kernel

end RCompress.Deflate.Coupled.Nibble
