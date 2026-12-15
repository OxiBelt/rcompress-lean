

namespace RCompress.LZ.Wave

/-- A preorder over candidate witnesses. Distinct witnesses may
    have equal cost and need not be identified in the carrier. -/
structure Preference (α : Type) where
  le : α → α → Prop
  dec : ∀ a b, Decidable (le a b)
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c

namespace Preference

variable {α : Type} (g : Preference α)

def test (x y : α) : Bool := @decide _ (g.dec x y)

theorem yes (x y : α) : g.test x y ↔ g.le x y :=
  @decide_eq_true_eq _ (g.dec x y) |>.to_iff

def apart (x y : α) := ¬g.le x y ∧ ¬g.le y x

def put (x : α) : List α → List α
  | [] => [x]
  | y::ys =>
    if g.test y x then y::ys
    else if g.test x y then put x ys
    else y :: put x ys

def prune (xs : List α) := xs.foldr g.put []

structure Frontier (p : α → Prop) (xs : List α) : Prop where
  valid : ∀ x ∈ xs, p x
  covers : ∀ y, p y → ∃ x ∈ xs, g.le x y
  separate : xs.Pairwise g.apart

theorem insert (x : α) (ys : List α) (prior : ys.Pairwise g.apart) :
    g.Frontier (· ∈ x::ys) (g.put x ys) := by
  induction ys with
  | nil =>
    exact ⟨fun _ h => h,fun y h => ⟨y,h,g.refl _⟩,by simp [put]⟩
  | cons y ys ih =>
    obtain ⟨old,rest⟩ := List.pairwise_cons.mp prior
    have r := ih rest
    rw [put]
    split
    next better =>
      refine ⟨fun _ h => List.mem_cons_of_mem _ h,?_,prior⟩
      intro z mem
      rcases List.mem_cons.mp mem with eq|present
      · subst z;exact ⟨y,List.mem_cons_self,(g.yes ..).mp better⟩
      · exact ⟨z,present,g.refl _⟩
    next keep =>
      split
      next drop =>
        refine ⟨?_,?_,r.separate⟩
        · intro z hit
          rcases List.mem_cons.mp (r.valid z hit) with eq|tail
          · exact List.mem_cons.mpr (.inl eq)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)
        · intro z hit
          rcases List.mem_cons.mp hit with eq|hit
          · subst z;exact r.covers x List.mem_cons_self
          rcases List.mem_cons.mp hit with eq|tail
          · subst z
            obtain ⟨a,hit,low⟩ := r.covers x List.mem_cons_self
            exact ⟨_,hit,g.trans low ((g.yes ..).mp drop)⟩
          · exact r.covers z (List.mem_cons_of_mem _ tail)
      next incomparable =>
        refine ⟨?_,?_,List.pairwise_cons.mpr ⟨?_,r.separate⟩⟩
        · intro z hit
          simp only [List.mem_cons] at hit ⊢
          rcases hit with eq|tail
          · exact .inr (.inl eq)
          · have l := List.mem_cons.mp (r.valid z tail)
            exact l.imp_right Or.inr
        · intro z hit
          by_cases eq : z = y
          · subst z;exact ⟨_,List.mem_cons_self,g.refl y⟩
          simp only [List.mem_cons,eq,false_or] at hit
          obtain ⟨a,seen,le⟩ := r.covers z (List.mem_cons.mpr hit)
          exact ⟨a,List.mem_cons_of_mem _ seen,le⟩
        · intro z hit
          rcases List.mem_cons.mp (r.valid z hit) with eq|tail
          · subst z
            exact ⟨fun h => keep ((g.yes ..).mpr h),fun h => incomparable ((g.yes ..).mpr h)⟩
          · exact old z tail

end Preference
end RCompress.LZ.Wave

namespace RCompress.LZ.Wave.Preference

variable {α : Type} (g : Preference α)

theorem basic (xs : List α) : g.Frontier (· ∈ xs) (g.prune xs) := by
  induction xs with
  | nil =>
    exact ⟨fun _ h => h,fun _ h => (by cases h),.nil⟩
  | cons x xs ih =>
    have next := g.insert x _ ih.separate
    refine ⟨?_,?_,next.separate⟩
    · intro y hit
      exact List.mem_cons.mpr ((List.mem_cons.mp (next.valid y hit)).imp_right (ih.valid _))
    · intro y hit
      rcases List.mem_cons.mp hit with eq|seen
      · subst y;exact next.covers x List.mem_cons_self
      · obtain ⟨z,member,under⟩ := ih.covers y seen
        obtain ⟨a,keep,lower⟩ := next.covers z (List.mem_cons_of_mem x member)
        exact ⟨a,keep,g.trans lower under⟩

theorem prune_ok {p : α → Prop} {xs : List α} (valid : ∀ x ∈ xs, p x)
    (cover : ∀ y, p y → ∃ x ∈ xs, g.le x y) : g.Frontier p (g.prune xs) := by
  have ok := g.basic xs
  refine ⟨fun x h => valid x (ok.valid x h),?_,ok.separate⟩
  intro y hit
  obtain ⟨z,live,le⟩ := cover y hit
  obtain ⟨a,mem,yes⟩ := ok.covers z live
  exact ⟨a,mem,g.trans yes le⟩

theorem unique {xs : List α} {x y : α} (sep : xs.Pairwise g.apart)
    (one : x ∈ xs) (two : y ∈ xs) (le : g.le x y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp one with eq|here
    · subst x
      rcases List.mem_cons.mp two with eq|there
      · exact eq.symm
      · exact ((head _ there).1 le).elim
    · rcases List.mem_cons.mp two with eq|there
      · subst y;exact ((head _ here).2 le).elim
      · exact ih rest here there

def comparisons (x : α) : List α → Nat
  | [] => 0
  | y::ys => if g.test y x then 1 else 2 + comparisons x ys

theorem per_element (x : α) (xs : List α) : g.comparisons x xs ≤ 2*xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons y ys ih => rw [comparisons,List.length_cons];split <;> omega

def cost : List α → Nat
  | [] => 0
  | x::xs => g.comparisons x (g.prune xs) + cost xs

theorem length_put (x : α) (xs : List α) : (g.put x xs).length ≤ xs.length+1 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [put,List.length_cons]
    split
    · rw [List.length_cons];omega
    · split
      · omega
      · rw [List.length_cons];omega

theorem length (xs : List α) : (g.prune xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (g.length_put x _) (Nat.succ_le_succ ih)

theorem work (xs : List α) : g.cost xs + xs.length ≤ xs.length * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have old := g.length xs
    have cmp := g.per_element x (g.prune xs)
    rw [cost,List.length_cons,Nat.succ_mul,Nat.mul_succ];omega

end RCompress.LZ.Wave.Preference

namespace RCompress.LZ.Wave.Preference

variable {α : Type} (g : Preference α)

theorem keep_all {x : α} {xs : List α} (new : ∀ y ∈ xs, g.apart x y) :
    g.put x xs = xs ++ [x] ∧ g.comparisons x xs = 2*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons y ys ih =>
    have ⟨first,rest⟩ := List.forall_mem_cons.mp new
    have left := mt (g.yes x y).mp first.1
    have right := mt (g.yes y x).mp first.2
    obtain ⟨eq,cost⟩ := ih rest
    rw [put,ite_eq_right right,ite_eq_right left,eq,comparisons,
      ite_eq_right right,cost,List.length_cons]
    exact ⟨rfl,by omega⟩

theorem sharp {xs : List α} (sep : xs.Pairwise g.apart) :
    g.prune xs = xs.reverse ∧ g.cost xs + xs.length = xs.length * xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have ⟨first,rest⟩ := List.pairwise_cons.mp sep
    have ⟨eq,cost⟩ := ih rest
    have all : ∀ y ∈ g.prune xs, g.apart x y :=
      fun y hit => first y ((g.basic xs).valid _ hit)
    obtain ⟨keep,amount⟩ := g.keep_all all
    change g.put x (g.prune xs) = _ ∧ _
    rw [eq,List.length_reverse] at amount
    rw [keep,List.reverse_cons,Preference.cost,eq,amount,List.length_cons,
      Nat.succ_mul xs.length (xs.length+1),Nat.mul_succ xs.length xs.length]
    exact ⟨rfl,by omega⟩

end RCompress.LZ.Wave.Preference
