import RCompress.Cost.ActiveCharge

namespace RCompress.Zstd.FSE
open Wire

variable {m n k : Nat} {d : Description} {xs : Bytes}

def symbolBudget (bytes : Nat) := 12*bytes - 19

theorem DescriptionSpec.bound (ok : DescriptionSpec m k d xs) :
    d.weights.length ≤ symbolBudget xs.length := by
  obtain ⟨_,_,_,field,log,_,_,enough,counts,_,eq⟩ := ok
  obtain ⟨_,rfl⟩ := field_iff.mp field
  have len := congrArg List.length eq
  simp only [unpack_length,List.length_append,low_length] at len
  obtain ⟨_,z,use,lenC,fee⟩ := counts.splitBill
  have plenty : 32 ≤ 2^d.log := Nat.pow_le_pow_right (by decide : 0 < 2) log
  have two : 2 ≤ distinct d.weights := enough
  obtain ⟨base,first,more⟩ := use.initial plenty two
  unfold symbolBudget
  split at fee
  next zero => omega
  next some =>
    by_cases many : 3 ≤ distinct d.weights
    · have := more many;omega
    · omega

theorem DescriptionSpec.resize (ok : DescriptionSpec m k d xs)
    (room : d.weights.length ≤ n) : DescriptionSpec m n d xs := by
  obtain ⟨_,_,_,i,a,b,_,f,c,r,eq⟩ := ok
  exact ⟨_,_,_,i,a,b,room,f,c,r,eq⟩

theorem readAny {rest : Bytes} :
    readDescription m (symbolBudget xs.length) xs = some (d,rest) ↔
      ∃ k front, DescriptionSpec m k d front ∧ xs = front++rest := by
  constructor
  · intro hit
    obtain ⟨_,spec,eq⟩ := description_iff.mp hit
    exact ⟨_,_,spec,eq⟩
  · rintro ⟨_,front,spec,rfl⟩
    exact (spec.resize (n := symbolBudget (front++rest).length)
      (Nat.le_trans spec.bound (by unfold symbolBudget;rw [List.length_append];omega))).read _

end RCompress.Zstd.FSE
