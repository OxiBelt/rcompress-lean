import RCompress.Core.BudgetEvents

namespace RCompress.SeriesCost.Events

variable {α : Type} {price : α → Bill} {rows : List (List α)} {s : Summary}

structure Valid (price : α → Bill) (rows : List (List α)) (s : Summary) : Prop where
  bound : s.events.length ≤ rows.length
  hit : ∀ w, s.low ≤ w → ∃ xs, Fits price w rows xs ∧ (bill price xs).bytes = quote s w
  lower : ∀ w xs, Fits price w rows xs → s.low ≤ w ∧ quote s w ≤ (bill price xs).bytes

theorem valid (got : build price rows = some s) : Valid price rows s := by
  induction rows generalizing s with
  | nil =>
    cases got
    refine ⟨Nat.le_refl _,fun w _ => ⟨_,⟨.nil,Nat.zero_le _⟩,rfl⟩,?_⟩
    rintro w xs ⟨uses,_⟩
    cases uses; exact ⟨Nat.zero_le _,Nat.le_refl _⟩
  | cons xs rows ih =>
    rw [build] at got
    obtain ⟨r,e,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨t,tail,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨⟨achieve,minimum⟩,small⟩ := row_ok e
    obtain ⟨size,attain,lower⟩ := ih tail
    refine ⟨by simp only [merge,List.length_append,List.length_cons]; omega,?_,?_⟩
    · intro w le
      obtain ⟨l,h⟩ := Nat.max_le.mp le
      obtain ⟨a,⟨left,room⟩,cost⟩ := achieve _ l
      obtain ⟨ys,⟨used,cap⟩,fee⟩ := attain _ h
      exact ⟨_,⟨.cons left used,Nat.max_le.mpr ⟨room,cap⟩⟩,
        by rw [bill,plus,add];simp only [cost,fee]⟩
    · rintro w plan ⟨used,cap⟩
      cases used with
      | @cons a ys _ _ member rest =>
        obtain ⟨l,h⟩ := Nat.max_le.mp cap
        obtain ⟨la,feeA⟩ := minimum w a ⟨member,l⟩
        obtain ⟨lb,feeB⟩ := lower w ys ⟨rest,h⟩
        exact ⟨Nat.max_le.mpr ⟨la,lb⟩,by rw [add];exact Nat.add_le_add feeA feeB⟩

theorem complete {xs : List α} (size : ∀ opts ∈ rows, opts.length ≤ 2) (used : Uses rows xs) :
    ∃ s, build price rows = some s := by
  induction used with
  | nil => exact ⟨_,rfl⟩
  | @cons x xs opts rows hit _ ih =>
    obtain ⟨cap,later⟩ := List.forall_mem_cons.mp size
    obtain ⟨s,found⟩ := ih later
    have someRow : ∃ r, row price opts = some r := by
      rcases opts with _|⟨a,_|⟨b,_|_⟩⟩
      · contradiction
      · exact ⟨_,rfl⟩
      · rw [row]; split <;> exact ⟨_,rfl⟩
      · simp at cap
    obtain ⟨a,yes⟩ := someRow
    exact ⟨merge a s,by simp [build,yes,found]⟩

end RCompress.SeriesCost.Events
