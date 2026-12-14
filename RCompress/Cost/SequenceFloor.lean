import RCompress.Formats.Zstd.PatchFixed

namespace RCompress.Zstd.Compact
open Seq.Count

variable {p : Rule} {n : Nat} {ts : Seq.Tables} {old new : Option Seq.Tables}
  {zs : List Sequence} {xs : Bytes}

theorem count_floor (n : Nat) : 1 ≤ (Seq.writeAmount n).length := by
  rw [Quotient.amount_eq,Quotient.amount]
  split <;> first | decide | (split <;> decide)

theorem mode_floor (spec : Seq.TablesSpec old ts xs) : 1 ≤ xs.length := by
  cases spec with
  | tables mode _ _ _ =>
    rw [List.length_append,List.length_append,List.length_append,mode.2.2.2.1]
    omega

theorem entropy_floor (spec : Seq.Payload ts n zs xs) : 1 ≤ xs.length := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := spec
  rw [Reverse.finish_size];omega

theorem zero_short {a : Bytes} (ok : Seq.Amount 0 a) : a = [0] := by
  have shape := (normal (p := .firstByte) (Or.inl ok)).2
  rcases shape with rfl|⟨⟨_,bad⟩,_⟩
  · decide +kernel
  · exact False.elim (by cases bad <;> contradiction)

theorem minimum_tail (ok : Allows p old zs new xs) :
    1 ≤ (shrink p xs).length ∧
      (p = Rule.firstByte → shrink p xs = xs ∨ 3 ≤ (shrink p xs).length) := by
  rcases ok with spec|⟨rfl,rfl,rfl,rfl⟩
  · cases spec with
    | none amount =>
      rw [zero_short amount]
      exact ⟨Nat.le_refl _,fun _ => Or.inl rfl⟩
    | @some n ts count header bits qs pos amount tables payload =>
      have hit : Seq.Count.read p (count++(header++bits)) = some (n,header++bits) :=
        exact.mpr ⟨_,Or.inl amount,rfl⟩
      have bound := count_floor n
      have mode := mode_floor tables
      have ent := entropy_floor payload
      rw [List.append_assoc,rewrite hit,List.length_append,List.length_append]
      exact ⟨by omega,fun _ => Or.inr (by omega)⟩
  · exact ⟨by decide,by intro h;contradiction⟩

end RCompress.Zstd.Compact
