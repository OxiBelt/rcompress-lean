import RCompress.Formats.Deflate.JointBuckets

namespace RCompress.Deflate.JointFixed.Calendar
open LZ

abbrev Table := Array (List Nat)

def read (q : Table) (n : Nat) := q[n]?.getD []

def add (q : Table) (s : Span) :=
  q.setIfInBounds s.hi (s.distance :: read q s.hi)

def build (top : Nat) : List Span → Table
  | [] => Array.replicate (top+1) []
  | s::ss => add (build top ss) s

theorem size (top : Nat) (ss : List Span) : (build top ss).size = top+1 := by
  induction ss with
  | nil => exact Array.size_replicate
  | cons s ss ih => rw [build,add,Array.size_setIfInBounds,ih]

theorem read_add (q : Table) (s : Span) (n : Nat) (live : n < q.size) :
    read (add q s) n = if n = s.hi then s.distance :: read q n else read q n := by
  by_cases same : n = s.hi
  · subst n
    rw [read,add,Array.getElem?_setIfInBounds_self,ite_eq_left live,ite_eq_left rfl];rfl
  · rw [read,add,Array.getElem?_setIfInBounds_ne (Ne.symm same),ite_eq_right same];rfl

theorem list {n top : Nat} (live : n ≤ top) (ss : List Span) :
    read (build top ss) n = (ss.filter fun s => decide (n = s.hi)).map Span.distance := by
  induction ss with
  | nil =>
    rw [read,build,Array.getElem?_replicate,ite_eq_left (Nat.lt_succ_of_le live)]
    rfl
  | cons s ss ih =>
    rw [build,read_add _ _ _ (by rw [size];omega),ih,List.filter_cons]
    by_cases eq : n = s.hi <;> simp [eq]

theorem member {n top d : Nat} (live : n ≤ top) {ss : List Span} :
    d ∈ read (build top ss) n ↔ ∃ s ∈ ss, n = s.hi ∧ s.distance = d := by
  rw [list live,List.mem_map]
  simp only [List.mem_filter,decide_eq_true_eq,and_assoc]

end RCompress.Deflate.JointFixed.Calendar

namespace RCompress.Deflate.JointFixed.Calendar
open LZ

def count (q : Table) : Nat → Nat
  | 0 => 0
  | n+1 => count q n + (read q n).length

theorem increment (q : Table) (s : Span) {n : Nat} (live : n ≤ q.size) :
    count (add q s) n = count q n + (if s.hi < n then 1 else 0) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,count,ih (by omega),read_add _ _ _ live]
    by_cases same : n = s.hi
    · subst n;simp [List.length_cons];omega
    · rw [ite_eq_right same]
      split <;> split <;> omega

theorem total {top : Nat} {ss : List Span} (bounded : ∀ s ∈ ss, s.hi ≤ top) :
    count (build top ss) (top+1) = ss.length := by
  induction ss with
  | nil =>
    have empty (n : Nat) (le : n ≤ top+1) : count (build top []) n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [count,ih (by omega),list (by omega : n ≤ top)];rfl
    exact empty _ (Nat.le_refl _)
  | cons s ss ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp bounded
    rw [build,increment _ _ (Nat.le_of_eq (size _ _).symm),ih more,ite_eq_left (Nat.lt_succ_of_le first),
      List.length_cons]

end RCompress.Deflate.JointFixed.Calendar
