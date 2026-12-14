import RCompress.Formats.Zstd.PriceSeries

namespace RCompress.Zstd.Retarget.Archive
open SeriesCost Events

def countedSaving (n : Nat) := if n < 256 then 4 else 1
def segmentSaving (n : Nat) :=
  if n < 256 then 0 else if n < 65792 then 1 else if n < 2^32 then 3 else 7

theorem sizes (q : Request) :
    (fee (encode q .counted)).bytes =
      (fee (encode q .segment)).bytes + countedSaving q.count ∧
    (fee (encode q .segment)).bytes =
      (fee (encode q .unknown)).bytes + segmentSaving q.count := by
  simp only [fee,total]
  change 5+1+idWidth (idTag q.dict)+sizeWidth .counted (sizeTag .counted q.count) =
      5+0+idWidth (idTag q.dict)+sizeWidth .segment (sizeTag .segment q.count)+_ ∧
    5+0+idWidth (idTag q.dict)+sizeWidth .segment (sizeTag .segment q.count) =
      5+1+idWidth (idTag q.dict)+sizeWidth .unknown (sizeTag .unknown q.count)+_
  simp [sizeTag,countedSaving,segmentSaving]
  all_goals repeat' split
  all_goals simp [sizeWidth,Form.single,Descriptor.sizeBytes] <;> omega

variable {q : Request} {allow : Forms} {s : Summary} {e : Drop}

theorem event (got : row fee (menu q allow) = some s) (seen : e ∈ s.events) :
    let f := multi allow
    Feasible q f ∧ Feasible q .segment ∧ allow .segment = true ∧
    ((target q f ≤ q.count ∧ e.peak = q.count ∧
      e.amount = (fee (encode q f)).bytes-(fee (encode q .segment)).bytes) ∨
     (q.count < target q f ∧ e.peak = target q f ∧
      e.amount = (fee (encode q .segment)).bytes-(fee (encode q f)).bytes)) := by
  simp only [menu,List.filterMap_cons,List.filterMap_nil,option] at got
  by_cases first : allow (multi allow) = true ∧ Feasible q (multi allow)
  · by_cases second : allow .segment = true ∧ Feasible q .segment
    · simp only [ite_eq_left first,ite_eq_left second] at got
      unfold row at got
      dsimp only at got
      have left : (fee (encode q (multi allow))).peak = target q (multi allow) :=
        encode_window first.2.2.1
      have right : (fee (encode q .segment)).peak = q.count :=
        encode_window second.2.2.1
      refine ⟨first.2,second.2,second.1,?_⟩
      split at got
      next le =>
        cases got
        simp only [ordered,List.mem_singleton] at seen
        subst e
        exact .inl ⟨by rwa [left,right] at le,right,rfl⟩
      next more =>
        cases got
        simp only [ordered,List.mem_singleton] at seen
        subst e
        exact .inr ⟨by omega,left,rfl⟩
    · simp [first,second,row] at got
      subst s; contradiction
  · by_cases second : allow .segment = true ∧ Feasible q .segment
    · simp [first,second,row] at got
      subst s; contradiction
    · simp [first,second,row] at got

theorem saving (got : row fee (menu q allow) = some s)
    (seen : e ∈ s.events) (live : s.low < e.peak) (pos : 0 < e.amount) :
    (allow .unknown = false ∧ e.peak = q.count ∧ 1024 < e.peak ∧ e.amount = 1) ∨
    (allow .unknown = true ∧ e.peak = rounded q.need ∧
      e.amount = segmentSaving q.count ∧ q.count < e.peak) := by
  obtain ⟨_,_,_,two⟩ := event got seen
  obtain ⟨x,y⟩ := sizes q
  have low := Grid.monotone (Nat.zero_le (Grid.ceiling q.need))
  rw [Grid.zero] at low
  have floor : min (rounded q.need) q.count ≤ s.low := by
    obtain ⟨h,eligible,_⟩ := (row_ok got).1.1 _ (Nat.le_refl _)
    obtain ⟨f,kind,_,yes,rfl⟩ := forms eligible.1
    have le := eligible.2
    simp only [fee,encode_window yes.2.1] at le
    rcases kind with rfl|rfl
    · unfold multi at le
      split at le <;> exact Nat.le_trans (Nat.min_le_left ..) le
    · exact Nat.le_trans (Nat.min_le_right ..) le
  cases active : allow .unknown <;>
    simp only [multi,active,↓reduceIte,Bool.false_eq_true,target,Form.single,rounded] at two floor ⊢ <;>
    simp only [true_and,false_and,false_or,or_false,reduceCtorEq] <;>
    unfold countedSaving at x <;> split at x <;> omega

end RCompress.Zstd.Retarget.Archive
