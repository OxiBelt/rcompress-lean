import RCompress.Formats.Zstd.Sizing

namespace RCompress.Zstd.Backward.Floor
open RCompress.Zstd.Quotient RCompress.Zstd.Seq RCompress.Wire

def check (t : Book) (n m : Nat) :=
  (List.range n).all fun i => (List.range m).all fun j =>
    let z := atCell t i j
    decide (z.1 < n ∧ 4 ≤ z.2)

theorem tables : check ll 4 litBands.length ∧ check ml 3 matchBands.length := by
  decide +kernel

theorem read {t : Book} {n m i j : Nat} (ok : check t n m) (x : i < n) (y : j < m) :
    (atCell t i j).1 < n ∧ 4 ≤ (atCell t i j).2 := by
  have row := List.all_eq_true.mp ok i (List.mem_range.mpr x)
  exact of_decide_eq_true (List.all_eq_true.mp row j (List.mem_range.mpr y))

def Valid (s : Class) := s.ll < 4 ∧ s.ml < 3

theorem next {q : Sequence} {s : Class} (ok : sized q) (prior : Valid s) :
    Valid (applySymbols (codes q) s).1 ∧ 13 ≤ extra q + (applySymbols (codes q) s).2 := by
  obtain ⟨x,y,z⟩ := ok
  have left := read tables.1 prior.1 (Band.find_lt lit_valid (Nat.zero_le _) (show q.literals < 131072 by omega))
  have right := read tables.2 prior.2 (Band.find_lt match_valid y (by omega))
  refine ⟨⟨left.1,right.1⟩,?_⟩
  have off (i : Nat) : 5 ≤ i + updateBits i := by unfold updateBits;split <;> omega
  have fee := off q.offset.log2
  simp only [applySymbols,codes,extra]
  omega

theorem guarantee {qs : List Sequence} (ok : ∀ q ∈ qs, sized q) :
    Valid (tally qs).state ∧ 13*(qs.length-1) ≤ (tally qs).bits := by
  induction qs with
  | nil =>
    exact ⟨by unfold Valid;decide +kernel,Nat.zero_le _⟩
  | cons q qs ih =>
    have tail := ih (fun a ha => ok _ (List.mem_cons_of_mem _ ha))
    have head := next (ok _ List.mem_cons_self) tail.1
    refine ⟨head.1,?_⟩
    change 13*((q::qs).length-1) ≤ (prepend q (tally qs)).bits
    simp only [List.length_cons,prepend,count_eq]
    split <;> omega

theorem run {qs : List Sequence} {c : Context} {r t : Repeats} {h a v : Bytes}
    (ok : Executes c r h a qs v t) : 13*(qs.length-1) ≤ (tally qs).bits := by
  apply (guarantee _).2
  induction ok with
  | last => simp
  | next small _ _ _ _ _ _ ih => exact List.forall_mem_cons.mpr ⟨small,ih⟩

def loop := Sequence.mk 0 1 4

def witness (n : Nat) := Sequence.mk 1 1 4 :: List.replicate n loop

theorem repeats (n : Nat) :
    tally (List.replicate n loop) = ⟨⟨0,0⟩,13*(n-1),n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change prepend loop (tally (List.replicate n loop)) = _
    rw [ih]
    have move : applySymbols (codes loop) ⟨0,0⟩ = (⟨0,0⟩,13) := by decide +kernel
    have free : extra loop = 0 := by decide +kernel
    simp only [prepend,move,free,Summary.mk.injEq,true_and,and_true]
    split <;> omega

theorem tight (n : Nat) : tally (witness n) = ⟨⟨1,0⟩,13*n,n+1⟩ := by
  change prepend ⟨1,1,4⟩ (tally (List.replicate n loop)) = _
  rw [repeats]
  have move : applySymbols (codes ⟨1,1,4⟩) ⟨0,0⟩ = (⟨1,0⟩,13) := by decide +kernel
  have free : extra ⟨1,1,4⟩ = 0 := by decide +kernel
  simp only [prepend,move,free,Summary.mk.injEq,true_and,and_true]
  split <;> omega

end RCompress.Zstd.Backward.Floor
