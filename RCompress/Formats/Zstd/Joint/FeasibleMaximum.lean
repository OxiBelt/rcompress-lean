import RCompress.Formats.Zstd.Joint.SharedSamples

namespace RCompress.Zstd.Joined.Stored.Compact.Context
open Box

def peak : List Peak → Option Peak
  | [] => none
  | x::xs =>
    match peak xs with
    | none => some x
    | some y => if x.value < y.value then some y else some x

def Best (xs : List Peak) : Option Peak → Prop
  | none => xs = []
  | some y => y ∈ xs ∧ ∀ z ∈ xs, z.value ≤ y.value

theorem highest (xs : List Peak) : Best xs (peak xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [peak]
    cases h : peak xs with
    | none =>
      rw [h,Best] at ih
      subst xs
      simp [Best]
    | some y =>
      rw [h,Best] at ih
      simp only
      split
      next higher =>
        rw [Best,List.forall_mem_cons]
        exact ⟨List.mem_cons_of_mem _ ih.1,Int.le_of_lt higher,ih.2⟩
      next current =>
        rw [Best,List.forall_mem_cons]
        exact ⟨List.mem_cons_self,Int.le_refl _,fun z seen =>
          Int.le_trans (ih.2 z seen) (Int.le_of_not_gt current)⟩

def testMax (l : Peak) (cs ps : List Peak) (credit : Int) :=
  match peak cs, peak ps with
  | some x, some y => decide (l.value + x.value + y.value ≤ credit)
  | _, _ => true

theorem test_iff (l : Peak) (cs ps : List Peak) (credit : Int) :
    testMax l cs ps credit ↔ ∀ x ∈ cs, ∀ y ∈ ps, Margin credit l x y := by
  have first := highest cs
  have second := highest ps
  unfold testMax
  cases a : peak cs with
  | none =>
    rw [a,Best] at first
    simp [first]
  | some x =>
    rw [a,Best] at first
    cases b : peak ps with
    | none =>
      rw [b,Best] at second
      simp [second]
    | some y =>
      rw [b,Best] at second
      simp only [decide_eq_true_eq,Margin]
      refine ⟨fun cost p seen q hit => ?_,fun ok => ok _ first.1 _ second.1⟩
      have := first.2 p seen
      have := second.2 q hit
      omega

def project (i : Nat) (t : Table) (credit : Int) := t.ls.all fun l =>
  testMax l (t.cs.filter fun c => decide (0 < c.pos ∧ l.pos+3*c.pos ≤ i))
    (t.ps.filter fun p => decide (p.pos < l.pos)) credit

theorem projection {i : Nat} {t : Table} {credit : Int} : project i t credit ↔ Checks i t credit := by
  simp only [project,List.all_eq_true,test_iff,List.mem_filter,decide_eq_true_eq,Checks]
  constructor
  · intro all l hl c hc p hp active
    exact all _ hl _ ⟨hc,active.1,active.2.2⟩ _ ⟨hp,active.2.1⟩
  · rintro all l hl c ⟨hc,pos,low⟩ p ⟨hp,short⟩
    exact all _ hl _ hc _ hp ⟨pos,short,low⟩

def fast (u : Bool) (i : Nat) (x y : Ledger) :=
  accept u i x y && (decide (i < 4) || project i (cache u i x y) (difference x y))

theorem fast_iff {i : Nat} {u : Bool} {x y : Ledger} : fast u i x y ↔ Lower u i x y := by
  by_cases tiny : i < 4
  · simp [fast,tiny,guard,Nat.not_le.mpr tiny,small tiny]
  · simp only [fast,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,tiny,
      false_or,projection,cached]

end RCompress.Zstd.Joined.Stored.Compact.Context
