import RCompress.Algorithms.FooterSize
import RCompress.Formats.Container.DirectoryCredit

namespace RCompress.Container.Activation

abbrev Charge := Nat → Nat

def Monotone (f : Charge) := ∀ ⦃x y⦄, x ≤ y → f x ≤ f y

def active (events : List Nat) (guess : Nat) :=
  events.countP (fun t => decide (t ≤ guess))

def quote (f : Charge) (base : Nat) (events : List Nat) (guess : Nat) :=
  f (base+active events guess)

/-- Any encoding of length x must have at least its price. -/
def Least (price : Nat → Nat) (x : Nat) :=
  price x = x ∧ ∀ y, price y ≤ y → x ≤ y

def frame (b : Nat) := b + SelfSize.width b

theorem frame_mono : Monotone frame :=
  fun _ _ h => Nat.add_le_add h (SelfSize.mono h)

end RCompress.Container.Activation

namespace RCompress.Container.Activation

def sweep (f : Charge) (base : Nat) : List Nat → Nat
  | [] => f base
  | t::ts => if t ≤ f base then sweep f (base+1) ts else f base

def arrange (ts : List Nat) := ts.mergeSort (fun x y => decide (x ≤ y))

def solve (f : Charge) (base : Nat) (ts : List Nat) := sweep f base (arrange ts)

def probes (f : Charge) (base : Nat) : List Nat → Nat
  | [] => 0
  | t::ts => if t ≤ f base then 1+probes f (base+1) ts else 1

end RCompress.Container.Activation

namespace RCompress.Container.Activation

variable {f : Charge} {ts : List Nat}

theorem start (f : Charge) (mono : Monotone f) (b : Nat) (events : List Nat) (y : Nat) :
    f b ≤ quote f b events y := mono (Nat.le_add_right ..)

theorem raised {t y : Nat} (b : Nat) (yes : t ≤ y) :
    quote f b (t::ts) y = quote f (b+1) ts y := by
  simp [quote,active,yes,Nat.add_assoc,Nat.add_comm]

theorem minimum (mono : Monotone f) (base : Nat) (order : ts.Pairwise (· ≤ ·)) :
    Least (quote f base ts) (sweep f base ts) := by
  induction ts generalizing base with
  | nil => simp [Least,quote,active,sweep]
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    rw [sweep]
    split
    next yes =>
      obtain ⟨fixed,least⟩ := ih (base+1) tail
      have seen : t ≤ sweep f (base+1) ts := by
        have lt := Nat.le_trans yes (mono (Nat.le_succ base))
        have keep := start f mono (base+1) ts (sweep f (base+1) ts)
        rw [fixed] at keep
        exact Nat.le_trans lt keep
      constructor
      · rwa [raised base seen]
      · intro y fit
        have has := Nat.le_trans yes (Nat.le_trans (start f mono base (t::ts) y) fit)
        rw [raised base has] at fit
        exact least _ fit
    next no =>
      have none : active (t::ts) (f base) = 0 := by
        apply List.countP_eq_zero.mpr
        intro a mem
        have le : t ≤ a := (List.mem_cons.mp mem).elim (fun h => h ▸ Nat.le_refl _) (head _)
        simp;omega
      exact ⟨by rw [quote,none,Nat.add_zero],fun y h =>
        Nat.le_trans (start f mono base (t::ts) y) h⟩

theorem order (ts : List Nat) : (arrange ts).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp;omega) (by simp;omega) ts
  simpa only [arrange,decide_eq_true_eq] using h

theorem perm (ts : List Nat) : (arrange ts).Perm ts := List.mergeSort_perm ..

theorem reorder (f : Charge) (b : Nat) {a z : List Nat} (p : a.Perm z) :
    quote f b a = quote f b z := by
  funext x
  rw [quote,quote,active,active,p.countP_eq]

theorem optimal (mono : Monotone f) (b : Nat) (events : List Nat) :
    Least (quote f b events) (solve f b events) := by
  rw [← reorder f b (perm events)]
  exact minimum mono b (order events)

end RCompress.Container.Activation

namespace RCompress.Container.Activation

variable {f : Charge}

theorem range (mono : Monotone f) (b : Nat) (ts : List Nat) :
    f b ≤ solve f b ts ∧ solve f b ts ≤ f (b+ts.length) := by
  have eq := (optimal mono b ts).1
  rw [← eq]
  exact ⟨start _ mono _ _ _,mono (Nat.add_le_add_left List.countP_le_length _)⟩

theorem work (mono : Monotone f) (b : Nat) {ts : List Nat} (sorted : ts.Pairwise (· ≤ ·)) :
    probes f b ts = min ts.length (active ts (sweep f b ts) + 1) := by
  induction ts generalizing b with
  | nil => simp [probes]
  | cons t ts ih =>
    obtain ⟨head,order⟩ := List.pairwise_cons.mp sorted
    rw [sweep,probes,List.length_cons]
    split
    next yes =>
      have eq := (minimum mono (b+1) order).1
      have le := start f mono (b+1) ts (sweep f (b+1) ts)
      rw [eq] at le
      have hit := Nat.le_trans yes (Nat.le_trans (mono (Nat.le_succ b)) le)
      have add : active (t::ts) (sweep f (b+1) ts) = active ts (sweep f (b+1) ts) + 1 :=
        by simp [active,hit]
      rw [ih _ order,add];omega
    next no =>
      have zero : active (t::ts) (f b) = 0 := by
        apply List.countP_eq_zero.mpr
        intro x h
        have : t ≤ x := (List.mem_cons.mp h).elim (fun e => e ▸ Nat.le_refl _) (head _)
        simp;omega
      rw [zero];omega

theorem probes_sorted (mono : Monotone f) (b : Nat) (ts : List Nat) :
    probes f b (arrange ts) = min ts.length (active ts (solve f b ts)+1) := by
  rw [work mono _ (order ts),(perm ts).length_eq,active,(perm ts).countP_eq];rfl

end RCompress.Container.Activation

namespace RCompress.Container.Activation.Examples

/-- Filtering every candidate size in the independent cost interval. -/
def roots (b : Nat) (ts : List Nat) :=
  (List.range' (frame b) (frame (b+ts.length)-frame b+1)).filter
    fun y => decide (quote frame b ts y = y)

def ladders (b : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (ladders b n).flatMap fun ts =>
    [0,frame b-1,frame b,frame b+1,frame b+2,frame b+3,frame b+9].map (·::ts)

theorem small (x : Nat) (yes : x < 128) : frame x = x+1 := by
  have h : SelfSize.width x ≤ 1 := Wire.Varint.size_iff.mpr ⟨by decide,yes⟩
  have := (SelfSize.fits x).1
  unfold frame
  omega

theorem wider (x : Nat) (lo : 128 ≤ x) (hi : x < 16384) : frame x = x+2 := by
  have h : SelfSize.width x ≤ 2 := Wire.Varint.size_iff.mpr ⟨by decide,hi⟩
  have l : ¬SelfSize.width x ≤ 1 := fun e => (Nat.not_lt_of_ge lo) (Wire.Varint.size_iff.mp e).2
  unfold frame
  omega

theorem sorted {a b : List Nat} (p : a.Perm b) (h : b.Pairwise (· ≤ ·)) : arrange a = b :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) (order a) h ((perm a).trans p)

theorem unsorted : sweep frame 1 [3,2] = 2 ∧
    quote frame 1 [3,2] 2 = 3 ∧ solve frame 1 [3,2] = 4 := by
  rw [sweep,solve,sorted (List.Perm.swap 2 3 []) (by decide),quote,
    show active [3,2] 2 = 1 by decide +kernel]
  simp [sweep,small 1 (by decide),small 2 (by decide),small 3 (by decide)]

theorem ambiguous : quote frame 1 [3] 2 = 2 ∧ quote frame 1 [3] 3 = 3 ∧
    solve frame 1 [3] = 2 := by
  rw [quote,quote,show active [3] 2 = 0 by decide +kernel,
    show active [3] 3 = 1 by decide +kernel,solve,show arrange [3] = [3] by decide +kernel]
  simp [sweep,small 1 (by decide),small 2 (by decide)]

theorem skip : frame 127 = 128 ∧ frame 128 = 130 ∧
    solve frame 127 [128,130] = 131 := by
  rw [solve,sorted (List.Perm.refl [128,130]) (by decide)]
  simp [sweep,small 127 (by decide),wider 128 (by decide) (by decide),
    wider 129 (by decide) (by decide)]

end RCompress.Container.Activation.Examples
