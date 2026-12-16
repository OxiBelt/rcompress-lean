import RCompress.Formats.Zstd.Reverse.ShortestDemand

namespace RCompress.Zstd.Backward.Short
open RCompress.Zstd.Backward.Cost

def triple (a b c : Nat) : Cube × Link := (⟨some a,some b,some c⟩,.same)

def hard (ds : List Nat) := ds.flatMap fun b =>
  (ds.erase b).flatMap fun a => (ds.erase b).map fun c => triple a b c

theorem hard_length (ds : List Nat) :
    (hard ds).length = ds.length*((ds.length-1)*(ds.length-1)) := by
  apply Alphabet.cardinal
  intro b hit
  rw [Alphabet.cardinal (m := ds.length-1)
    (by intro x _; rw [List.length_map,List.length_erase_of_mem hit]),
    List.length_erase_of_mem hit]

theorem unique {ds : List Nat} (ok : ds.Nodup) : (hard ds).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  rw [hard,List.pairwise_flatMap]
  constructor
  · intro b _
    rw [List.pairwise_flatMap]
    have rest := List.nodup_iff_pairwise_ne.mp (ok.erase b)
    constructor
    · intro a _
      rw [List.pairwise_map]
      exact rest.imp (by simp [triple])
    · apply rest.imp
      intro a x ne p one q two eq
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp one
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp two
      simp [triple] at eq
      exact ne eq.1
  · apply (List.nodup_iff_pairwise_ne.mp ok).imp
    intro b x ne p one q two eq
    obtain ⟨a,_,left⟩ := List.mem_flatMap.mp one
    obtain ⟨z,_,right⟩ := List.mem_flatMap.mp two
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp left
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp right
    simp [triple] at eq
    exact ne eq.2.1

def needFour (entry : Cube × Link) := decide (3 < tokens entry.1 entry.2)

theorem characterization (q : Cube) (k : Link) : needFour (q,k) ↔
    slots q = 3 ∧ k = .same ∧ adjacent q = false := by
  have le := size q
  rw [needFour,decide_eq_true_eq]
  unfold tokens extra
  split <;> grind

theorem precisely {ds : List Nat} (ok : ds.Nodup) (q : Cube) (k : Link) :
    (q,k) ∈ (Alphabet.menu ds).filter needFour ↔ (q,k) ∈ hard ds := by
  rw [List.mem_filter,Alphabet.correct ok,characterization,hard,List.mem_flatMap]
  constructor
  · rintro ⟨⟨inside,eligible⟩,full,rfl,diff⟩
    clear eligible
    obtain ⟨x,y,z⟩ := q
    cases x <;> cases y <;> cases z <;> simp [slots,bit] at full
    case some.some.some a b c =>
      simp [adjacent,equalBound] at diff
      exact ⟨b,inside.2.1 b rfl,List.mem_flatMap.mpr ⟨a,
        (List.mem_erase_of_ne diff.1).mpr (inside.1 _ rfl),
        List.mem_map.mpr ⟨c,(List.mem_erase_of_ne (Ne.symm diff.2)).mpr
          (inside.2.2 _ rfl),rfl⟩⟩⟩
  · rintro ⟨b,center,seen⟩
    obtain ⟨a,left,right⟩ := List.mem_flatMap.mp seen
    obtain ⟨c,last,eq⟩ := List.mem_map.mp right
    have x : a ≠ b := by intro h;subst a;exact ok.not_mem_erase left
    have y : b ≠ c := by intro h;subst c;exact ok.not_mem_erase last
    unfold triple at eq;cases eq
    refine ⟨⟨⟨atom (List.mem_of_mem_erase left),atom center,atom (List.mem_of_mem_erase last)⟩,
        trivial⟩,rfl,rfl,?_⟩
    simp [adjacent,equalBound,x,y]

theorem deficit {ds : List Nat} (ok : ds.Nodup) :
    ((Alphabet.menu ds).filter needFour).length = ds.length*((ds.length-1)*(ds.length-1)) := by
  have clean : ((Alphabet.menu ds).filter needFour).Nodup :=
    List.Pairwise.filter _ (Alphabet.distinct ok)
  have eq := (List.perm_ext_iff_of_nodup clean (unique ok)).mpr
    (fun z => precisely ok z.1 z.2)
  exact eq.length_eq.trans (hard_length ds)

end RCompress.Zstd.Backward.Short
