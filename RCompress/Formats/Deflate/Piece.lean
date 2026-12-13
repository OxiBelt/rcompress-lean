import RCompress.Formats.Deflate.FastDeflate

namespace RCompress.Deflate.Split
open LZ Wire

inductive Piece
  | plain (data : Bytes)
  | fixed (tokens : List Token)
  | dynamic (book : Dynamic.Books) (header : Bits) (tokens : List Token)

def Valid (h xs : Bytes) : Piece → Prop
  | .plain out => out = xs ∧ xs.length ≤ 65535
  | .fixed ts => Expands limits h ts xs
  | .dynamic b header ts => Expands limits h ts xs ∧ Dynamic.HeaderSpec .complete b header ∧
      Ready b.ll b.dd ts

def bits (pos : Nat) (last : Bool) : Piece → Bits
  | .plain xs => last :: false :: false :: Stored.write (padding (pos+3)) xs
  | .fixed ts => fixedBlock last ts
  | .dynamic b head ts => last :: false :: true :: (head ++ body b.ll b.dd ts)

def advance : Piece → Nat → Nat
  | .plain xs, i => i+3+padding (i+3)+32+8*xs.length
  | .fixed ts, i => i+Reprice.accumulate fixedPrice ts 10
  | .dynamic b head ts, i => i+Reprice.size b head ts

theorem monotone (p : Piece) (i j : Nat) (le : i ≤ j) : advance p i ≤ advance p j := by
  cases p <;> simp only [advance,padding] <;> omega

theorem increment (p : Piece) (i m : Nat) :
    advance p (i+8*m) = advance p i+8*m := by
  cases p <;> simp only [advance,padding] <;> omega

variable {h xs : Bytes} {p : Piece}

theorem good (ok : Valid h xs p) (pos : Nat) (last : Bool) :
    Block .complete 32768 pos h last xs (bits pos last p) ∧
    advance p pos = pos + (bits pos last p).length := by
  cases p with
  | plain out =>
    obtain ⟨rfl,le⟩ := ok
    refine ⟨.stored (Stored.write_valid le _),?_⟩
    simp only [advance,bits,List.length_cons,Stored.write_count];omega
  | fixed ts =>
    refine ⟨fixed_block ok ..,?_⟩
    simp only [bits,advance,fixedBlock,List.length_cons,fixed_body_length ts 1,
      Reprice.count_sum,Bellman.sum_bill fixedPrice ts 1]
    omega
  | dynamic b head ts =>
    obtain ⟨legal,desc,live⟩ := ok
    refine ⟨.dynamic desc ⟨_,body_encoding.mpr ⟨live,rfl⟩,legal⟩,?_⟩
    simp only [advance,Reprice.size_eq _ live,bits,List.length_cons,List.length_append];omega

end RCompress.Deflate.Split
