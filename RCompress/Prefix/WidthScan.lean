import RCompress.Prefix.Nested

namespace RCompress.PrefixCode.PM

def shift (i : Nat) (ns : List Nat) := ns.map (· - i)

theorem shift_add (i j : Nat) (ns : List Nat) : shift j (shift i ns) = shift (i+j) ns := by
  simp [shift,List.map_map,Function.comp_def,Nat.sub_sub]

theorem split_widths (a b : Nat) (ns : List Nat) :
    widths (a+b) ns = widths a ns ++ widths b (shift a ns) := by
  induction a generalizing ns with
  | zero => simp [widths,shift]
  | succ a ih =>
    have eq : shift a (dec ns) = shift (a+1) ns := by
      rw [show dec ns = shift 1 ns by rfl,shift_add,Nat.add_comm]
    rw [Nat.succ_add,widths,ih,widths,eq,List.cons_append]

theorem skip_zero (n : Nat) (ns : List Nat) : widths n (0::ns) = widths n ns := by
  induction n generalizing ns with
  | zero => rfl
  | succ n ih =>
    rw [widths,widths,show occupied (0::ns) = occupied ns by simp [occupied],
      show dec (0::ns) = 0 :: dec ns by rfl,ih]

theorem equal_run {ns : List Nat} {n : Nat} (ok : ∀ k ∈ ns, n ≤ k) :
    widths n ns = List.replicate n ns.length := by
  induction n generalizing ns with
  | zero => rfl
  | succ n ih =>
    have all : occupied ns = ns.length :=
      List.length_filter_eq_length_iff.mpr fun k mem => decide_eq_true (by have := ok k mem;omega)
    have tail : ∀ i ∈ dec ns, n ≤ i := by
      intro i mem
      obtain ⟨k,here,rfl⟩ := List.mem_map.mp mem
      have := ok k here
      omega
    rw [widths,all,ih tail,dec_size,List.replicate_succ]

theorem empty_widths (n : Nat) : widths n [] = List.replicate n 0 :=
  equal_run (by simp)

def runs (i n h : Nat) : List Nat → List Nat
  | [] => List.replicate n 0
  | k::ks =>
    let copies := k-i
    List.replicate copies h ++ runs k (n-copies) (h-1) ks

theorem runs_eq {ns : List Nat} {i n : Nat} (sorted : Sorted ns)
    (ok : ∀ k ∈ ns, i ≤ k ∧ k ≤ i+n) :
    runs i n ns.length ns = widths n (shift i ns) := by
  induction ns generalizing i n with
  | nil => exact (empty_widths _).symm
  | cons k ks ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
    obtain ⟨small,order⟩ := List.pairwise_cons.mp sorted
    have le : k-i ≤ n := by omega
    have front : ∀ j ∈ shift i (k::ks), k-i ≤ j := by
      intro j mem
      obtain ⟨z,here,rfl⟩ := List.mem_map.mp mem
      rcases List.mem_cons.mp here with rfl | later
      · exact Nat.le_refl _
      · have := small z later;omega
    have tail : ∀ j ∈ ks, k ≤ j ∧ j ≤ k+(n-(k-i)) :=
      fun j mem => ⟨small j mem,by have := b j mem;omega⟩
    have eq := split_widths (k-i) (n-(k-i)) (shift i (k::ks))
    rw [Nat.add_sub_of_le le,shift_add,Nat.add_sub_of_le a.1,
      show shift k (k::ks) = 0 :: shift k ks by simp [shift],skip_zero,equal_run front] at eq
    rw [eq,runs,List.length_cons,Nat.add_sub_cancel,ih order tail]
    simp [shift]

def scan (n : Nat) (ns : List Nat) := runs 0 n ns.length ns

theorem scan_eq {ns : List Nat} {n : Nat} (ok : Sorted ns) (bound : ∀ k ∈ ns, k ≤ n) :
    scan n ns = widths n ns := by
  have valid : ∀ k ∈ ns, 0 ≤ k ∧ k ≤ 0+n := by simpa
  simpa [scan,shift] using runs_eq ok valid

end RCompress.PrefixCode.PM
