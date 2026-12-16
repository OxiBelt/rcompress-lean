import RCompress.Formats.Zstd.Huffman.Alternating.MenuMinimum

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

/-- A signed unit contributes exactly one mass. Zero may occur
    internally while the remaining mass is positive. -/
def values (remaining : Nat) : List Int :=
  if remaining = 0 then [] else -1 :: (List.range (remaining+1)).map (fun i : Nat => (i : Int))

theorem choices {m : Nat} {x : Int} :
    x ∈ values m ↔ 0 < m ∧ -1 ≤ x ∧ x.natAbs ≤ m := by
  rw [values]
  split
  · simp_all
  · simp only [List.mem_cons,List.mem_map,List.mem_range]
    constructor
    · rintro (rfl|⟨i,lt,rfl⟩) <;> omega
    · rintro ⟨_,_,_⟩
      by_cases h : x = -1
      · exact .inl h
      exact .inr ⟨x.toNat,by omega,by omega⟩

def tables (m : Nat) : Nat → List Distribution
  | 0 => if m = 0 then [[]] else []
  | k+1 => if m = 0 then [[]] else
      (values m).flatMap (fun x => (tables (m-x.natAbs) k).map (x::·))

theorem allTables {m k : Nat} {ps : Distribution} :
    ps ∈ tables m k ↔ Fits m ps ∧ ps.length ≤ k := by
  induction k generalizing m ps with
  | zero =>
    cases ps <;> simp [tables,Fits] <;> split <;> simp_all
  | succ k ih =>
    rw [tables]
    split
    next empty =>
      subst m
      cases ps <;> simp [Fits]
    next live =>
      cases ps with
      | nil => simp [Fits,live]
      | cons x ps =>
        simp only [List.mem_flatMap,List.mem_map,List.cons.injEq,choices,ih,
          Fits,List.length_cons,Nat.succ_le_succ_iff]
        constructor
        · rintro ⟨a,⟨lo,sign,fit⟩,rest,⟨ok,cap⟩,rfl,rfl⟩
          exact ⟨⟨lo,sign,fit,ok⟩,cap⟩
        · rintro ⟨⟨lo,sign,fit,ok⟩,cap⟩
          exact ⟨x,⟨lo,sign,fit⟩,ps,⟨ok,cap⟩,rfl,rfl⟩

end RCompress.Zstd.Huffman.Alternating
