import RCompress.Formats.Zstd.Reverse.DeferredCount

namespace RCompress.Zstd.Backward.Deferred.Catalog
open LZ

private theorem disjoint {xs : List Nat} {f : Nat → List Pattern}
    (field : Pattern → Nat) (uniq : xs.Nodup)
    (each : ∀ x ∈ xs, (f x).Nodup) (key : ∀ x ∈ xs, ∀ p ∈ f x, field p = x) :
    (xs.flatMap f).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨each,?_⟩
  refine List.Pairwise.imp_of_mem ?_ uniq
  intro a b ha hb diff p hp q hq eq
  subst q
  exact diff ((key a ha p hp).symm.trans (key b hb p hq))

theorem flags : flags2.Nodup ∧ flags3.Nodup ∧ flags5.Nodup := by decide +kernel

theorem first_unique {xs : List Nat} (uniq : xs.Nodup) : (first xs).Nodup := by
  refine disjoint (fun p => p.fields.a) uniq ?_ ?_
  · intro a _
    rw [aa,List.nodup_iff_pairwise_ne,List.pairwise_map]
    refine List.Pairwise.imp ?_ flags.1
    rintro ⟨x,t⟩ ⟨y,u⟩ ne
    simp_all
  · intro a _ p h
    obtain ⟨⟨x,t⟩,_,rfl⟩ := List.mem_map.mp h
    rfl

theorem second_unique {xs : List Nat} (uniq : xs.Nodup) : (second xs).Nodup := by
  refine disjoint (fun p => p.fields.a) uniq ?_ ?_
  · intro a _
    refine disjoint (fun p => p.fields.b) (uniq.erase a) ?_ ?_
    · intro b _
      rw [ab,List.nodup_iff_pairwise_ne,List.pairwise_map]
      refine List.Pairwise.imp ?_ flags.2.1
      rintro ⟨x,y,t⟩ ⟨u,v,w⟩ ne
      simp_all
    · intro b _ p h
      obtain ⟨⟨_,_,_⟩,_,rfl⟩ := List.mem_map.mp h
      rfl
  · intro a _ p h
    obtain ⟨_,_,m⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨_,_,_⟩,_,rfl⟩ := List.mem_map.mp m
    rfl

theorem third_unique {xs : List Nat} (uniq : xs.Nodup) : (third xs).Nodup := by
  refine disjoint (fun p => p.fields.a) uniq ?_ ?_
  · intro a _
    refine disjoint (fun p => p.fields.b) (uniq.erase a) ?_ ?_
    · intro b _
      refine disjoint (fun p => p.fields.c) ((uniq.erase a).erase b) ?_ ?_
      · intro c _
        rw [abc,List.nodup_iff_pairwise_ne,List.pairwise_map]
        refine List.Pairwise.imp ?_ flags.2.2
        rintro ⟨x,y,z,t,f⟩ ⟨u,v,w,r,s⟩ ne
        simp_all
      · intro c _ p h
        obtain ⟨⟨_,_,_,_,_⟩,_,rfl⟩ := List.mem_map.mp h
        rfl
    · intro b _ p h
      obtain ⟨_,_,m⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨_,_,_,_,_⟩,_,rfl⟩ := List.mem_map.mp m
      rfl
  · intro a _ p h
    obtain ⟨_,_,m⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,n⟩ := List.mem_flatMap.mp m
    obtain ⟨⟨_,_,_,_,_⟩,_,rfl⟩ := List.mem_map.mp n
    rfl

theorem unique {xs : List Nat} (uniq : xs.Nodup) : (all xs).Nodup := by
  rw [all,List.nodup_cons,List.nodup_append,List.nodup_append]
  refine ⟨?_,⟨⟨first_unique uniq,second_unique uniq,?_⟩,third_unique uniq,?_⟩⟩
  all_goals simp only [first,second,third,aa,ab,abc,List.mem_append,List.mem_flatMap,List.mem_map]
  · rintro ((⟨_,_,⟨_,_⟩,_,e⟩|⟨_,_,_,_,⟨_,_,_⟩,_,e⟩)|⟨_,_,_,_,_,_,⟨_,_,_,_,_⟩,_,e⟩) <;> cases e
  · rintro _ ⟨_,_,⟨_,_⟩,_,rfl⟩ _ ⟨_,_,_,_,⟨_,_,_⟩,_,rfl⟩
    exact fun e => by cases e
  · rintro _ (⟨_,_,⟨_,_⟩,_,rfl⟩|⟨_,_,_,_,⟨_,_,_⟩,_,rfl⟩) _ ⟨_,_,_,_,_,_,⟨_,_,_,_,_⟩,_,rfl⟩ <;>
      exact fun e => by cases e

theorem nodup (cap : Nat) : (all (LZ.through cap)).Nodup :=
  unique (List.nodup_range' ..)

end RCompress.Zstd.Backward.Deferred.Catalog
