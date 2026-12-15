import RCompress.Algorithms.Waves.DirectSearch

namespace RCompress.LZ.Wave.Joint

def cross {α β : Type} (xs : List α) (ys : List β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem cross_size {α β : Type} (xs : List α) (ys : List β) :
    (cross xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    rw [cross,List.flatMap_cons,List.length_append,List.length_map,← cross,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem member {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β}
    (one : x ∈ xs) (two : y ∈ ys) : (x,y) ∈ cross xs ys :=
  List.mem_flatMap.mpr ⟨x,one,List.mem_map.mpr ⟨y,two,rfl⟩⟩

variable {σ τ : Type} [DecidableEq σ] {xs : List (Row σ τ)} {states : List σ}
    {g : Tariff σ τ} {w cap i : Nat} {a : Graph}

theorem separate {β : Type} (key : Row σ τ → β)
    (total : ∀ x y, key x = key y → Row.le x y ∨ Row.le y x)
    (sep : xs.Pairwise (Row.order σ τ).apart) : (xs.map key).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  refine sep.imp ?_
  intro x y apart eq
  exact (total x y eq).elim apart.1 apart.2

theorem bits {b : Nat} (sep : xs.Pairwise (Row.order σ τ).apart)
    (short : ∀ x ∈ xs, x.code.state ∈ states ∧ x.code.bits ≤ b) :
    xs.length ≤ states.length*(b+1) := by
  let key := fun x : Row σ τ => (x.code.state,x.code.bits)
  have nd : (xs.map key).Nodup := by
    apply separate _ _ sep
    intro x y eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    unfold Row.le Direct.Back.Better
    by_cases le : x.back.price < y.back.price ∨
        (x.back.price = y.back.price ∧ y.back.room ≤ x.back.room)
    · exact .inl ⟨a,Nat.le_of_eq b,le⟩
    · exact .inr ⟨a.symm,Nat.le_of_eq b.symm,by omega⟩
  have enough := nd.length_le_of_subset (l₂ := cross states (List.range (b+1))) (by
    intro x hit
    obtain ⟨z,mem,rfl⟩ := List.mem_map.mp hit
    have ⟨state,room⟩ := short z mem
    exact member state (List.mem_range.mpr (Nat.lt_succ_of_le room)))
  rwa [List.length_map,cross_size,List.length_range] at enough

theorem profiles (ok : (Row.order σ τ).Frontier (Viable g a w cap i) xs)
    (wide : 0 < w) (finite : ∀ x ∈ xs, x.code.state ∈ states) :
    xs.length ≤ states.length*((a.input.size-i+1)*w) := by
  let key := fun x : Row σ τ => (x.code.state,x.back.price,x.back.room)
  have nd : (xs.map key).Nodup := by
    apply separate _ _ ok.separate
    intro x y eq
    obtain ⟨st,other⟩ := Prod.mk.inj eq
    obtain ⟨price,room⟩ := Prod.mk.inj other
    rcases Nat.le_total x.code.bits y.code.bits with low|high
    · exact .inl ⟨st,low,.inr ⟨price,Nat.le_of_eq room.symm⟩⟩
    · exact .inr ⟨st.symm,high,.inr ⟨price.symm,Nat.le_of_eq room⟩⟩
  let cells := cross states (cross (List.range (a.input.size-i+1)) (List.range w))
  have enough := nd.length_le_of_subset (l₂ := cells) (by
    intro x hit
    obtain ⟨z,mem,rfl⟩ := List.mem_map.mp hit
    have live := ok.valid z mem
    have source := sound a i _ live.1
    have low := Direct.Period.no_more source wide cap
    rw [remaining_length,← Direct.Back.price_eq wide source,← live.2.2.2] at low
    exact member (finite z mem) (member (List.mem_range.mpr (Nat.lt_succ_of_le low))
      (List.mem_range.mpr (live.good wide).1)))
  unfold cells at enough
  rwa [List.length_map,cross_size,cross_size,List.length_range,List.length_range] at enough

end RCompress.LZ.Wave.Joint

namespace RCompress.LZ.Wave.Joint

variable {σ τ : Type} [DecidableEq σ] {g : Tariff σ τ} {w cap i b : Nat}
    {a : Graph} {states : List σ}

theorem bound (wide : 0 < w)
    (valid : ∀ x, Viable g a w cap i x → x.code.state ∈ states ∧ x.code.bits ≤ b) :
    (initial g a w cap i).length ≤ states.length*min (b+1) ((a.input.size-i+1)*w) := by
  have f := stored g a wide cap i
  have l := bits f.separate (fun x hit => valid x (f.valid x hit))
  have h := profiles f wide (fun x hit => (valid x (f.valid x hit)).1)
  cases Nat.le_total (b+1) ((a.input.size-i+1)*w) with
  | inl le => rwa [Nat.min_eq_left le]
  | inr le => rwa [Nat.min_eq_right le]

omit [DecidableEq σ] in
theorem path {x : Row σ τ} (ok : Viable g a w cap i x) :
    x.tokens.length ≤ a.input.size-i ∧ x.code.tags.length = x.tokens.length := by
  have h := (sound a i _ ok.1).progress
  rw [remaining_length] at h
  exact ⟨h,Tariff.tags ok.2.2.1⟩

end RCompress.LZ.Wave.Joint
