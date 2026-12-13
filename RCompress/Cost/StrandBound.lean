import RCompress.Cost.ZeroDrop

namespace RCompress.Zstd.Huffman.WeightBound
open Wire FSE

variable {log cap i j k x : Nat} {d : Description} {xs : Bytes}
  {bs : Bits} {ws : List Nat}

theorem tokens (ok : DescriptionSpec log cap d xs) (i : Nat) :
    1 ≤ credits (2^d.log) i ∧ credits (2^d.log) i ≤ 2^d.log-1 := by
  have bound : 32 ≤ 2^d.log := Nat.pow_le_pow_right (by decide : 0 < 2) ok.valid.1
  unfold credits;omega

theorem decrease (ok : DescriptionSpec log cap d xs)
    (edge : (build d.log d.weights).Edge i x k bs) :
    credits (2^d.log) k + 1 ≤ credits (2^d.log) i + (2^d.log-1)*bs.length := by
  by_cases empty : bs = []
  · subst bs;exact zeroStep ok edge
  have enough := Nat.le_mul_of_pos_right (2^d.log-1) (List.length_pos_iff.mpr empty)
  have := (tokens ok i).1
  have := (tokens ok k).2;omega

theorem lanes (ok : DescriptionSpec log cap d xs)
    (run : Dual (build d.log d.weights) i j bs ws) :
    ∃ a b, a+b ≤ bs.length ∧
      (ws.length+1)/2 ≤ credits (2^d.log) i + (2^d.log-1)*a ∧
      ws.length/2 ≤ credits (2^d.log) j + (2^d.log-1)*b := by
  induction run with
  | final =>
    refine ⟨0,0,Nat.zero_le _,?_,?_⟩ <;> simp only [Nat.mul_zero,Nat.add_zero,List.length_cons,List.length_nil] <;>
      change 1 ≤ credits (2^d.log) _ <;> exact (tokens ok _).1
  | @next i j k x a bs ys transition _ ih =>
    obtain ⟨odd,even,used,later,early⟩ := ih
    have e := decrease ok transition
    refine ⟨a.length+even,odd,?_,?_,?_⟩
    · rw [List.length_append];omega
    · rw [List.length_cons,Nat.mul_add];omega
    · exact later

theorem wordLimit (ok : DescriptionSpec 6 12 d xs) {data : Bytes}
    (valid : DuoPayload (build d.log d.weights) ws data) (limit : data.length ≤ 2) :
    ws.length ≤ if d.log = 5 then 187 else 253 := by
  obtain ⟨_,i,j,left,right,rest,u,v,path,rfl⟩ := valid
  obtain ⟨a,b,total,first,second⟩ := lanes ok path
  have one := Nat.le_trans first (Nat.add_le_add_right (tokens ok i).2 _)
  have two := Nat.le_trans second (Nat.add_le_add_right (tokens ok j).2 _)
  rw [Reverse.finish_size,List.length_append,List.length_append,(prefix_iff.mp u).2,
    (prefix_iff.mp v).2,high_length,high_length] at limit
  change (d.log + d.log + rest.length)/8+1 ≤ 2 at limit
  have lo := ok.valid.1
  have hi := ok.valid.2.2.1
  rcases (by omega : d.log = 5 ∨ d.log = 6) with h | h <;> rw [h] at one two limit ⊢ <;>
    simp only [↓reduceIte,show (6 : Nat) ≠ 5 by decide] <;> omega

theorem payload (ok : DescriptionSpec 6 12 d xs) {data : Bytes}
    (valid : DuoPayload (build d.log d.weights) ws data) (full : 254 ≤ ws.length) :
    3 ≤ data.length := by
  by_cases hi : 3 ≤ data.length
  · exact hi
  have := wordLimit ok valid (by omega)
  split at this <;> omega

end RCompress.Zstd.Huffman.WeightBound
