import RCompress.Formats.Zstd.Reverse.AnchorAttainment
import RCompress.Formats.Zstd.Reverse.DemandAlphabet

namespace RCompress.Zstd.Backward.Anchor

theorem first (b : Repeats) (d : Nat) : (Zstd.move b d).first = d := by
  unfold Zstd.move;grind

theorem diverse {b : Repeats} (h : b.first ≠ b.second) (d : Nat) :
    (Zstd.move b d).first ≠ (Zstd.move b d).second := by
  rw [first]
  unfold Zstd.move
  grind

def menu (ds : List Nat) (b : Repeats) :=
  (ds.erase b.first).map (Request.mk 0) ++ ds.map (Request.mk 1)

def words (ds : List Nat) (b : Repeats) : Nat → List (List Request)
  | 0 => [[]]
  | n+1 => (menu ds b).flatMap fun q =>
    (words ds (Zstd.move b q.distance) n).map (q::·)

variable {ds : List Nat} {b : Repeats} {q : Request} {qs : List Request} {n : Nat}

theorem menu_iff (uniq : ds.Nodup) (diff : b.first ≠ b.second) :
    q ∈ menu ds b ↔ q.distance ∈ ds ∧ q.literals ≤ 1 ∧ Clear b q := by
  cases q
  simp only [menu,List.mem_append,List.mem_map,uniq.mem_erase_iff,Request.mk.injEq,Clear]
  grind

theorem member (uniq : ds.Nodup) (diff : b.first ≠ b.second) :
    qs ∈ words ds b n ↔ qs.length = n ∧
      (∀ q ∈ qs, q.distance ∈ ds ∧ q.literals ≤ 1) ∧ clean b qs := by
  induction n generalizing qs b with
  | zero => cases qs <;> simp [words,clean]
  | succ n ih =>
    cases qs with
    | nil => simp [words]
    | cons q qs =>
      simp only [words,List.mem_flatMap,List.mem_map,List.cons.injEq,List.length_cons,
        Nat.succ.injEq,List.forall_mem_cons,clean,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨a,h,rest,seen,rfl,rfl⟩
        obtain ⟨d,l,good⟩ := (menu_iff uniq diff).mp h
        have ⟨sz,other,passed⟩ := (ih (diverse diff _)).mp seen
        exact ⟨sz,⟨⟨d,l⟩,other⟩,good,passed⟩
      · rintro ⟨sz,⟨⟨d,l⟩,other⟩,good,passed⟩
        exact ⟨_,(menu_iff uniq diff).mpr ⟨d,l,good⟩,_,(ih (diverse diff _)).mpr
          ⟨sz,other,passed⟩,rfl,rfl⟩

theorem unique (uniq : ds.Nodup) (b : Repeats) (n : Nat) : (words ds b n).Nodup := by
  induction n generalizing b with
  | zero => simp [words]
  | succ n ih =>
    have choice : (menu ds b).Nodup := by
      rw [menu,List.nodup_append]
      refine ⟨List.pairwise_map.mpr (List.Pairwise.imp ?_ (uniq.erase _)),
        List.pairwise_map.mpr (List.Pairwise.imp ?_ uniq),?_⟩
      · exact fun h eq => h (Request.mk.inj eq).2
      · exact fun h eq => h (Request.mk.inj eq).2
      · simp
    rw [words]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro q _
      exact List.pairwise_map.mpr (List.Pairwise.imp (fun h eq => h (List.cons.inj eq).2) (ih _))
    · refine List.Pairwise.imp ?_ choice
      intro x y ne u a v d eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp d
      exact ne (List.cons.inj eq).1

theorem frequency (uniq : ds.Nodup) (diff : b.first ≠ b.second) (start : b.first ∈ ds) (n : Nat) :
    (words ds b n).length = (2*ds.length-1)^n := by
  induction n generalizing b with
  | zero => simp [words]
  | succ n ih =>
    have len : (menu ds b).length = 2*ds.length-1 := by
      rw [menu,List.length_append,List.length_map,List.length_map,List.length_erase_of_mem start]
      omega
    rw [words,Nat.pow_succ',← len]
    apply Alphabet.cardinal
    intro q hit
    rw [List.length_map,len]
    exact ih (diverse diff _) (by rw [first];exact ((menu_iff uniq diff).mp hit).1)

end RCompress.Zstd.Backward.Anchor
