import RCompress.Formats.Deflate.PriceStatistics

namespace RCompress.Deflate.Describe.Pulse.Flank

deriving instance ReflBEq, LawfulBEq for Bank

/-- The two flanks have lengths a+1 and b+1. -/
def shape (a b : Nat) := (entry a).add (entry b)

/-- A run of n+3 has n+1 interior sites. -/
def classes (n : Nat) := ((List.range (n+1)).map fun i => shape i (n-i)).eraseDups

def push (x : Bank) := x.add {full := 1}

theorem flip (a b : Nat) : shape a b = shape b a := by
  simp [shape,Bank.add,Nat.add_comm]

theorem move {a : Nat} (b : Nat) (large : 3 ≤ a) : shape (a+6) b = push (shape a b) := by
  rw [shape,Bank.over a 1 (Or.inr large)]
  simp [shape,push,Bank.add,Nat.add_assoc,Nat.add_comm]

theorem member (a b : Nat) : shape a b ∈ classes (a+b) :=
  List.mem_eraseDups.mpr (List.mem_map.mpr
    ⟨a,List.mem_range.mpr (by omega),by simp⟩)

theorem from_class {x : Bank} {n : Nat} (seen : x ∈ classes n) :
    ∃ a b, n = a+b ∧ x = shape a b := by
  obtain ⟨a,pos,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp seen)
  have := List.mem_range.mp pos
  exact ⟨a,n-a,by omega,rfl⟩

end RCompress.Deflate.Describe.Pulse.Flank

namespace RCompress.Deflate.Describe.Pulse.Flank

theorem push_inj {x y : Bank} (h : push x = push y) : x = y := by
  cases x;cases y;simp_all [push,Bank.add]

theorem lift (n : Nat) (big : 5 ≤ n) :
    (classes n).map push ⊆ classes (n+6) := by
  intro x mem
  obtain ⟨a,seen,rfl⟩ := List.mem_map.mp mem
  obtain ⟨b,c,rfl,rfl⟩ := from_class seen
  by_cases left : 3 ≤ b
  · rw [← move _ left,show b+c+6 = b+6+c by omega]
    exact member ..
  · rw [flip,← move _ (show 3 ≤ c by omega),show b+c+6 = c+6+b by omega]
    exact member ..

theorem reduce (n : Nat) (large : 11 ≤ n) :
    classes (n+6) ⊆ (classes n).map push := by
  intro x mem
  obtain ⟨a,b,eq,rfl⟩ := from_class mem
  by_cases big : 9 ≤ a
  · apply List.mem_map.mpr
    refine ⟨shape (a-6) b,?_,?_⟩
    · rw [show n = a-6+b by omega];exact member ..
    · rw [← move _ (show 3 ≤ a-6 by omega),Nat.sub_add_cancel (by omega)]
  · apply List.mem_map.mpr
    refine ⟨shape (b-6) a,?_,?_⟩
    · rw [show n = b-6+a by omega];exact member ..
    · rw [← move _ (show 3 ≤ b-6 by omega),Nat.sub_add_cancel (by omega),flip]

end RCompress.Deflate.Describe.Pulse.Flank

namespace RCompress.Deflate.Describe.Pulse.Flank

theorem nodup {α : Type} [BEq α] [LawfulBEq α] (xs : List α) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons,List.mem_eraseDups]
    exact ⟨by simp,nodup _⟩
termination_by xs.length
decreasing_by
  rw [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem cycle (n : Nat) (ready : 11 ≤ n) :
    (classes (n+6)).length = (classes n).length := by
  have old : (classes n).Nodup := nodup _
  have new : (classes (n+6)).Nodup := nodup _
  have perm : ((classes n).map push).Nodup :=
    List.pairwise_map.mpr (old.imp (fun h e => h (push_inj e)))
  have lo := perm.length_le_of_subset (lift n (by omega))
  have hi := new.length_le_of_subset (reduce n ready)
  rw [List.length_map] at lo hi
  omega

def price (n : Nat) := if n < 11 then (classes n).length else if n % 2 = 0 then 6 else 5

theorem first : ∀ n ∈ List.range 17, (classes n).length = price n ∧ price n ≤ 6 := by
  decide +kernel

theorem exact (n : Nat) : (classes n).length = price n ∧ price n ≤ 6 := by
  by_cases early : n < 17
  · exact first n (List.mem_range.mpr early)
  have large : 11 ≤ n-6 := by omega
  have same : price (n-6) = price n := by
    unfold price;simp only [ite_eq_right (show ¬ n-6 < 11 by omega),ite_eq_right (show ¬ n < 11 by omega),
      show (n-6)%2 = n%2 by omega]
  have eq := cycle _ large
  rw [Nat.sub_add_cancel (by omega)] at eq
  rw [eq,← same]
  exact exact (n-6)
termination_by n
decreasing_by omega

end RCompress.Deflate.Describe.Pulse.Flank

namespace RCompress.Deflate.Describe.Pulse.Flank
open Joint

def pieces (w a b : Nat) : List Batch := [⟨w,a⟩,⟨w,b⟩]

theorem collect_pair (w a b : Nat) : collect (pieces w a b) = shape a b := by
  simp [collect,pieces,shape,Bank.add]

theorem distinguishes {w a b c d : Nat} (positive : 0 < w) (small : w < 16) :
    shape a b = shape c d ↔ ∀ p, total p (pieces w a b) = total p (pieces w c d) := by
  have read (u v : Nat) : group (pieces w u v) w = pieces w u v := by
    simp [group,pieces]
  have eq := all (a := pieces w a b) (b := pieces w c d) positive small
  simpa only [stats,read,collect_pair] using eq

theorem maximum : (classes 12).length = 6 ∧ ∀ n, (classes n).length ≤ 6 :=
  ⟨by decide +kernel,fun n => Nat.le_trans (Nat.le_of_eq (exact n).1) (exact n).2⟩

end RCompress.Deflate.Describe.Pulse.Flank
