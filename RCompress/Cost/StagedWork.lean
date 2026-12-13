import RCompress.Cost.StagedLabels
import RCompress.Cost.ZstdRows

namespace RCompress.Zstd.BitPath.Stage
open RCompress.Zstd.Quotient LZ

variable {g : Graph} {i limit : Nat}

def Staged.count (s : Staged) := s.ending.length + s.earlier.length

theorem released_count (s : Staged) (p : Nat) : (s.release p).length = s.count := by
  simp [Staged.count,Staged.release]

theorem options_count (g : Graph) (bank : Ranges) (rows : Rows) (i : Nat) :
    (options g bank rows i true).length + (options g bank rows i false).length =
      proposed bank rows i := by
  simp only [options,proposed,spansAt]
  induction ((bank[i]?.getD []).flatMap Span.tokens) with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    cases t <;> simp only [emit,↓reduceIte,Bool.false_eq_true,List.length_nil,
      List.length_singleton,List.length_map] <;> omega

theorem same_proposals (ready : Live g) (limit : Nat) (here : i < g.input.size) :
    proposed (cache g) (view (compute g limit).rows) i =
    proposed (cache g) (view (build g limit)) i := by
  unfold proposed
  apply congrArg List.sum
  apply List.map_congr_left
  intro t mem
  have inRow : t ∈ (g.thin i).flatMap Span.tokens := by
    rw [← cached g ready.order i here];exact mem
  cases t with
  | lit => rfl
  | copy d n =>
    obtain ⟨s,hs,hit⟩ := List.mem_flatMap.mp inRow
    obtain ⟨rfl,lo,hi⟩ := Span.mem.mp hit
    have fit := (Graph.thin_valid hs lo hi).1.move.2
    exact congrArg (1 + ·) (row_equivalent ready limit fit).1.symm

def rowWork (limit : Nat) (t : Tables) (bank : Ranges) (i : Nat) :=
  proposed bank (view t.rows) i +
    visits i limit * (t.book[i]?.getD default).count

theorem row_limits (ready : Live g) (limit : Nat) (here : i < g.input.size) :
    let t := compute g limit
    let made := proposed (cache g) (view t.rows) i
    let bill := rowWork limit t (cache g) i
    made ≤ visits i limit * proposed (cache g) (view (build g limit)) i ∧
    bill ≤ 4*(g.limits.maxLength+limit+1) := by
  have short : Short g (view (compute g limit).rows) :=
    fun j hi => (computed ready limit).complete.2.2 j (Nat.zero_le _) hi
  have cap := proposal_limit (cached g ready.order) short here
  have small : ((compute g limit).book[i]?.getD default).count ≤ 4 :=
    ((computed ready limit).summary i (Nat.zero_le _) here).1
  have seen : visits i limit ≤ limit+1 := Nat.succ_le_succ (Nat.min_le_right ..)
  have total := Nat.mul_le_mul seen small
  dsimp only [rowWork]
  constructor
  · rw [same_proposals ready _ here]
    exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  · omega

theorem staged_work (ready : Live g) (limit : Nat) :
    ((List.range g.input.size).map (rowWork limit (compute g limit) (cache g))).sum ≤
      g.input.size*(4*(g.limits.maxLength+limit+1)) := by
  have loop (xs : List Nat) (bound : ∀ i ∈ xs, i < g.input.size) :
      (xs.map (rowWork limit (compute g limit) (cache g))).sum ≤
        xs.length*(4*(g.limits.maxLength+limit+1)) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨live,rest⟩ := List.forall_mem_cons.mp bound
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih rest) (row_limits ready limit live).2
  simpa using loop (List.range g.input.size) (fun _ => List.mem_range.mp)

/-- Units are one complete price, one partial price and one literal
    adjustment. Treating their tariffs separately gives the crossover. -/
structure Fees where
  full : Nat
  prepare : Nat
  release : Nat

def Fees.directBill (fees : Fees) (count calls : Nat) :=
  fees.full * count * calls

def Fees.stageBill (fees : Fees) (count retained calls : Nat) :=
  fees.prepare * count + fees.release * retained * calls

theorem enough_reuse (fees : Fees) (count retained calls : Nat) :
    fees.stageBill count retained calls < fees.directBill count calls ↔
    fees.prepare * count < (fees.full * count - fees.release * retained)*calls := by
  unfold Fees.stageBill Fees.directBill
  rw [Nat.sub_mul]
  omega

theorem extra_space (ready : Live g) (limit : Nat) :
    let book := (compute g limit).book
    book.size = g.input.size ∧ (book.toList.map Staged.count).sum ≤ 4*g.input.size := by
  have ok := computed ready limit
  have all (xs : List Staged) (good : ∀ p ∈ xs, p.count ≤ 4) :
      (xs.map Staged.count).sum ≤ 4*xs.length := by
    induction xs with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp good
      have := ih tail
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  refine ⟨ok.length,?_⟩
  have bound (s : Staged) (mem : s ∈ (compute g limit).book.toList) : s.count ≤ 4 := by
    obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp mem
    rw [Array.getElem?_toList] at atJ
    have live := (Array.getElem?_eq_some_iff.mp atJ).choose
    rw [ok.length] at live
    have := ok.summary j (Nat.zero_le _) live
    rw [atJ,Option.getD_some] at this
    exact this.1
  simpa [ok.length] using all _ bound

end RCompress.Zstd.BitPath.Stage
