import RCompress.Formats.Zstd.Templates.FastPrice

namespace RCompress.Zstd.Templates
open Wire Huffman

theorem exactSavings :
    ((List.finRange 241).map (fun a => (Reduction.fastHeader a).length)).sum = 2867 ∧
    ((List.finRange 241).map (fun a =>
      (FSE.Sparse.send true (Pairs.weights a)).length)).sum = 5166 ∧
    (List.finRange 241).countP (fun a =>
      decide ((Reduction.fastHeader a).length < (FSE.Sparse.send true (Pairs.weights a)).length)) = 223 := by
  simp only [constantSize,Reduction.Power.existing]
  exact ⟨Reduction.totals.1,Reduction.totals.2,Reduction.strictCount⟩

theorem localBest {old : Option Book} {xs : Bytes} {q : Plan} (ok : q.valid old xs) :
    ∃ winner, route old xs = some winner ∧ winner.bill xs.length ≤ q.bill xs.length := by
  by_cases reused : q.fresh = false
  · exact ⟨_,priorFirst ok reused,Nat.le_refl _⟩
  obtain ⟨b,flag⟩ := q
  have on : Pairs.Valid b xs := ok.1
  change ¬flag = false at reused
  have eq : flag = true := by cases flag <;> simp_all
  subst flag
  rw [route]
  split
  next a hit =>
    have h := (saving a b xs.length).1
    exact ⟨_,rfl,by omega⟩
  next =>
    have yes := (Reduction.accepts xs).mpr ⟨b,on⟩
    change xs.all (fun x => decide ((Reduction.earliest xs).val ≤ x.toNat)) = true at yes
    simp only [yes,↓reduceIte,Option.some.injEq,exists_eq_left',Plan.bill,
      Plan.overhead,Plan.tree]
    have := minimumFresh on
    omega

end RCompress.Zstd.Templates
