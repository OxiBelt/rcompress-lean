import RCompress.Algorithms.Waves.PriceCells

namespace RCompress.LZ.Wave.Local.Skip

abbrev Item := Mode × Nat

def cheaper (f : Fee) (x y : Item) := f x.1 ≤ f y.1
def ordered (f : Fee) (xs : Ages) := xs.Pairwise (cheaper f)

def keep (seen : Nat) : Ages → Ages
  | [] => []
  | a::xs =>
    if seen < a.2 then a::keep a.2 xs else keep seen xs

variable {seen : Nat} {f : Fee} {a b : Item} {xs : Ages}

theorem sub (xs : Ages) (seen : Nat) : (keep seen xs).Sublist xs := by
  induction xs generalizing seen with
  | nil => exact .slnil
  | cons a xs ih =>
    rw [keep]
    split
    · exact .cons_cons a (ih _)
    · exact .cons a (ih _)

theorem record (mem : a ∈ keep seen xs) : seen < a.2 := by
  induction xs generalizing seen with
  | nil => contradiction
  | cons y ys ih =>
    rw [keep] at mem
    split at mem
    next longer =>
      rcases List.mem_cons.mp mem with rfl|h
      · exact longer
      · exact Nat.lt_trans longer (ih h)
    next => exact ih mem

theorem increasing (xs : Ages) (seen : Nat) :
    (keep seen xs).Pairwise (fun a b => a.2 < b.2) := by
  induction xs generalizing seen with
  | nil => exact .nil
  | cons a xs ih =>
    rw [keep]
    split
    · exact List.pairwise_cons.mpr ⟨fun _ h => record h,ih _⟩
    · exact ih _

theorem represents (ok : ordered f xs) (mem : a ∈ xs) (pos : seen < a.2) :
    ∃ b ∈ keep seen xs, cheaper f b a ∧ a.2 ≤ b.2 := by
  induction xs generalizing seen with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨low,more⟩ := List.pairwise_cons.mp ok
    rw [keep]
    split
    next long =>
      rcases List.mem_cons.mp mem with eq|h
      · subst a;exact ⟨_,List.mem_cons_self,Nat.le_refl _,Nat.le_refl _⟩
      · by_cases le : a.2 ≤ y.2
        · exact ⟨_,List.mem_cons_self,low _ h,le⟩
        · obtain ⟨b,hit,cover⟩ := ih more h (Nat.lt_of_not_ge le)
          exact ⟨_,List.mem_cons_of_mem _ hit,cover⟩
    next no =>
      have ne : a ≠ y := by intro eq;subst a;omega
      exact ih more ((List.mem_cons.mp mem).resolve_left ne) pos

theorem cap {w : Nat} (le : ∀ x ∈ xs, x.2 ≤ w) :
    (keep seen xs).length ≤ min xs.length (w-seen) := by
  refine Nat.le_min.mpr ⟨(sub _ _).length_le,?_⟩
  induction xs generalizing seen with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp le
    rw [keep]
    split
    · have := ih (seen := x.2) more
      rw [List.length_cons];omega
    · exact Nat.le_trans (ih (seen := seen) more) (Nat.le_refl _)

end RCompress.LZ.Wave.Local.Skip

namespace RCompress.LZ.Wave.Local.Skip

variable {f : Fee} {a : Item} {xs : Ages}

def Valid (f : Fee) (xs : Ages) (cost : Item → Option Nat) :=
  ∀ a ∈ xs, ∀ p, cost a = some p →
  0 < a.2 ∧ ∀ b ∈ xs, cheaper f b a → a.2 ≤ b.2 → ∃ q, cost b = some q ∧ q ≤ p

theorem preserve (ok : ordered f xs) (cost : Item → Option Nat) (live : Valid f xs cost) :
    ((keep 0 xs).filterMap cost).min? = (xs.filterMap cost).min? := by
  have inside : (keep 0 xs).filterMap cost ⊆ xs.filterMap cost :=
    ((sub xs 0).filterMap cost).subset
  have cover (p : Nat) (h : p ∈ xs.filterMap cost) :
      ∃ q ∈ (keep 0 xs).filterMap cost, q ≤ p := by
    obtain ⟨x,here,eq⟩ := List.mem_filterMap.mp h
    have ⟨pos,close⟩ := live _ here p eq
    obtain ⟨y,present,fee,reach⟩ := represents ok here pos
    obtain ⟨q,hit,le⟩ := close y ((sub ..).subset present) fee reach
    exact ⟨_,List.mem_filterMap.mpr ⟨y,present,hit⟩,le⟩
  apply Option.ext
  intro z
  rw [List.min?_eq_some_iff,List.min?_eq_some_iff]
  constructor
  · rintro ⟨member,low⟩
    refine ⟨inside member,?_⟩
    intro p h
    obtain ⟨q,hit,le⟩ := cover p h
    exact Nat.le_trans (low _ hit) le
  · rintro ⟨member,low⟩
    obtain ⟨q,hit,le⟩ := cover z member
    obtain rfl := Nat.le_antisymm le (low q (inside hit))
    exact ⟨hit,fun _ h => low _ (inside h)⟩

def strict (f : Fee) (xs : Ages) := xs.Pairwise (fun x y => f x.1 < f y.1)

theorem necessary {seen : Nat} (inc : strict f xs) (kept : a ∈ keep seen xs) :
    ∀ b ∈ xs, b ≠ a → a.2 ≤ b.2 → f a.1 < f b.1 := by
  induction xs generalizing seen with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨first,more⟩ := List.pairwise_cons.mp inc
    intro b h ne le
    rw [keep] at kept
    split at kept
    next yes =>
      rcases List.mem_cons.mp kept with eq|tail
      · subst x;exact first b ((List.mem_cons.mp h).resolve_left ne)
      · rcases List.mem_cons.mp h with rfl|rest
        · have := record tail;omega
        · exact ih more tail _ rest ne le
    next no =>
      rcases List.mem_cons.mp h with rfl|rest
      · have := record kept;omega
      · exact ih more kept _ rest ne le

def testPrice (f : Fee) (a : Item) (age : Nat) := if a.2 ≤ age then 0 else f a.1+1

theorem exposes (inc : strict f xs) (kept : a ∈ keep 0 xs) :
    (∀ i j, i ≤ j → testPrice f a j ≤ testPrice f a i) ∧
    ∀ b ∈ xs, b ≠ a → f a.1+testPrice f a a.2 < f b.1+testPrice f a b.2 := by
  refine ⟨?_,?_⟩
  · intro i j le
    rw [testPrice,testPrice];split <;> split <;> omega
  · intro b mem ne
    rw [testPrice,ite_eq_left (Nat.le_refl _),testPrice]
    split
    next le => exact necessary inc kept b mem ne le
    next => omega

end RCompress.LZ.Wave.Local.Skip

namespace RCompress.LZ.Wave.Local.Skip

def reversed : Ages := [(⟨4,2⟩,1),(⟨4,0⟩,1)]
def charge (p : Item) := 1+p.1.stages

theorem unsorted :
    (reversed.map charge).min? = some 1 ∧
    ((keep 0 reversed).map charge).min? = some 3 := by decide

end RCompress.LZ.Wave.Local.Skip
