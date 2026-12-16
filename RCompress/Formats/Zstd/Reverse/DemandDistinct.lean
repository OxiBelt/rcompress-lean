import RCompress.Formats.Zstd.Reverse.DemandAlphabet

namespace RCompress.Zstd.Backward.Alphabet

private theorem rows {α β γ δ : Type} {xs : List α} {ys : α → List β}
    {zs : List γ} {f : α → β → γ → δ}
    (one : xs.Nodup) (two : ∀ x ∈ xs, (ys x).Nodup) (three : zs.Nodup)
    (inj : ∀ x y z a b c, f x y z = f a b c → x = a ∧ y = b ∧ z = c) :
    (xs.flatMap fun x => (ys x).flatMap fun y => zs.map (f x y)).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  rw [List.pairwise_flatMap]
  constructor
  · intro x fixed
    rw [List.pairwise_flatMap]
    constructor
    · intro y _
      rw [List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp three).imp (fun ne eq => ne ((inj _ _ _ _ _ _ eq).2.2))
    · apply (List.nodup_iff_pairwise_ne.mp (two x fixed)).imp
      intro y b diff u first v second eq
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp first
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp second
      exact diff ((inj _ _ _ _ _ _ eq).2.1)
  · apply (List.nodup_iff_pairwise_ne.mp one).imp
    intro x a diff u first v second eq
    obtain ⟨y,_,seen⟩ := List.mem_flatMap.mp first
    obtain ⟨b,_,again⟩ := List.mem_flatMap.mp second
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp seen
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp again
    exact diff ((inj _ _ _ _ _ _ eq).1)

theorem fields_unique {ds : List Nat} (distinct : ds.Nodup) : (fields ds).Nodup := by
  refine List.nodup_cons.mpr ⟨by simp,?_⟩
  apply List.nodup_iff_pairwise_ne.mpr
  rw [List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp distinct).imp (fun ne eq => ne (Option.some.inj eq))

theorem distinct {ds : List Nat} (ok : ds.Nodup) : (menu ds).Nodup := by
  have f := fields_unique ok
  have h : ∀ x ∈ ds, ((fields ds).erase (some x)).Nodup := fun _ _ => f.erase _
  have a : (plain ds).Nodup := by
    unfold plain
    apply rows f (fun _ _ => f) f
    simp
  have b : (first ds).Nodup := by
    unfold first
    apply rows ok h f
    simp
  have c : (second ds).Nodup := by
    unfold second
    apply rows ok h f
    simp
  have d : (third ds).Nodup := by
    unfold third
    apply rows ok (fun _ _ => f) f
    simp
  rw [menu,List.nodup_append,List.nodup_append,List.nodup_append]
  refine ⟨a,⟨b,⟨c,d,?_⟩,?_⟩,?_⟩
  all_goals
    simp only [plain,first,second,third,List.mem_append,List.mem_flatMap,List.mem_map]
    grind

theorem correct {ds : List Nat} (ok : ds.Nodup) {q : Cube} {k : Link} :
    (q,k) ∈ menu ds ↔ q.Inside (· ∈ ds) ∧ Kinded q k := by
  refine ⟨?_,fun h => ordinary h.1 h.2⟩
  have f := fields_unique ok
  rw [menu,List.mem_append,List.mem_append,List.mem_append]
  rintro (mem|mem|mem|mem)
  · obtain ⟨x,a,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨y,b,g⟩ := List.mem_flatMap.mp h
    obtain ⟨z,c,eq⟩ := List.mem_map.mp g
    cases eq
    exact ⟨⟨field_mem.mp a,field_mem.mp b,field_mem.mp c⟩,trivial⟩
  · obtain ⟨x,a,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨y,b,g⟩ := List.mem_flatMap.mp h
    obtain ⟨z,c,eq⟩ := List.mem_map.mp g
    cases eq
    have diff : some x ≠ y := by
      intro same;subst y;exact f.not_mem_erase b
    exact ⟨⟨atom a,field_mem.mp (List.mem_of_mem_erase b),field_mem.mp c⟩,rfl,diff⟩
  · obtain ⟨y,b,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨z,c,g⟩ := List.mem_flatMap.mp h
    obtain ⟨x,a,eq⟩ := List.mem_map.mp g
    cases eq
    have diff : some y ≠ z := by
      intro same;subst z;exact f.not_mem_erase c
    exact ⟨⟨field_mem.mp a,atom b,field_mem.mp (List.mem_of_mem_erase c)⟩,rfl,diff⟩
  · obtain ⟨z,c,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨y,b,g⟩ := List.mem_flatMap.mp h
    obtain ⟨x,a,eq⟩ := List.mem_map.mp g
    cases eq
    exact ⟨⟨field_mem.mp a,field_mem.mp b,atom c⟩,rfl⟩

theorem stable {q : Cube} {k : Link} (ok : Kinded q k) : normalize q k = k := by
  unfold normalize
  cases q with
  | mk a b c =>
    cases k <;> cases c <;> simp [Kinded,derive] at * <;> grind

theorem injective {ds : List Nat} (ok : ds.Nodup) {u v : Cube × Link}
    (a : u ∈ menu ds) (b : v ∈ menu ds) :
    (∀ n r, (expand (some u)).Holds n r ↔ (expand (some v)).Holds n r) ↔ u = v := by
  obtain ⟨x,k⟩ := u
  obtain ⟨y,j⟩ := v
  rw [← canonical,pack,pack,stable ((correct ok).mp a).2,stable ((correct ok).mp b).2,
      Option.some.injEq]

end RCompress.Zstd.Backward.Alphabet
