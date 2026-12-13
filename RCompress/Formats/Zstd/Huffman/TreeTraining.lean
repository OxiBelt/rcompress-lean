import RCompress.Formats.Zstd.Huffman.FullWeights
import RCompress.Formats.Zstd.Huffman.FourEncode

namespace RCompress.Zstd.Huffman.Training
open PrefixCode

def top (ls : List Nat) := ls.max?.getD 0

theorem peak {ls : List Nat} (ne : ls ≠ []) : top ls ∈ ls ∧ ∀ x ∈ ls, x ≤ top ls := by
  unfold top;cases e : ls.max? with
  | none => exact False.elim (ne (List.max?_eq_none_iff.mp e))
  | some => exact List.max?_eq_some_iff.mp e

def events (xs : Bytes) := xs.map UInt8.toNat
def extent (xs : Bytes) := top (events xs) + 1
def lengths (xs : Bytes) := learned 11 (extent xs) (events xs)
def varied (xs : Bytes) := xs.any (· != xs.headD 0)

variable {xs : Bytes}

theorem extent_max (xs : Bytes) : extent xs ≤ 256 := by
  by_cases ne : events xs ≠ []
  · obtain ⟨x,_,eq⟩ := List.mem_map.mp (peak ne).1
    rw [extent,← eq];exact x.toNat_lt
  · rw [extent,Classical.byContradiction ne];decide

theorem covered (xs : Bytes) : ∀ i ∈ events xs, i < extent xs := by
  intro i mem
  exact Nat.lt_succ_of_le ((peak (List.ne_nil_of_mem mem)).2 i mem)

theorem sparse (xs : Bytes) : PM.Sparse (histogram (extent xs) (events xs)) (lengths xs) 11 := by
  apply PM.sparse_ok (by decide)
  apply Nat.le_trans (PM.active_bound _)
  rw [histogram_size];have := extent_max xs;omega

theorem live {i : Nat} : 0 < width (lengths xs) i ↔ i ∈ events xs := by
  rw [(sparse xs).support,occurrence]
  exact ⟨And.right,fun h => ⟨covered xs _ h,h⟩⟩

theorem exact_size (xs : Bytes) : (lengths xs).length = extent xs :=
  (sparse xs).size.trans (histogram_size ..)

theorem notEmpty (xs : Bytes) : lengths xs ≠ [] := by
  apply List.length_pos_iff.mp
  rw [exact_size,extent];omega

def book (xs : Bytes) : Book :=
  let ls := lengths xs
  have shape := peak (notEmpty xs)
  ⟨ls,top ls,⟨(sparse xs).fits.level ((sparse xs).fits.2 _ shape.1),shape.2⟩⟩

theorem support (xs : Bytes) : Supported (book xs).alphabet xs := by
  intro c mem
  exact live.mpr (List.mem_map_of_mem mem)

theorem cap (xs : Bytes) : (book xs).depth ≤ 11 :=
  (sparse xs).fits.2 _ (peak (notEmpty xs)).1

theorem distinct (many : varied xs) :
    ∃ i ∈ events xs, ∃ j ∈ events xs, i ≠ j := by
  obtain ⟨c,mem,ne⟩ := List.any_eq_true.mp many
  have first : xs.headD 0 ∈ xs := by cases xs <;> simp_all
  exact ⟨_,List.mem_map_of_mem mem,_,List.mem_map_of_mem first,
    fun e => bne_iff_ne.mp ne (UInt8.toNat_inj.mp e)⟩

theorem nondegenerate (many : varied xs) : used (lengths xs) 11 = 2^11 := by
  rcases (sparse xs).shape with done|⟨one,only⟩
  · exact done
  have unique (i) (m : i ∈ events xs) :
      Present (lengths xs) i 1 ∧ ((lengths xs).take i).count 1 = 0 := by
    have pos := live.mpr m
    have p := width_spec pos
    have le := of_decide_eq_true (List.all_eq_true.mp one _ (List.mem_of_getElem? p.1))
    rw [show width (lengths xs) i = 1 by omega] at p
    exact ⟨p,by have := p.rank_lt;omega⟩
  obtain ⟨i,mi,j,mj,ne⟩ := distinct many
  have a := unique i mi
  have b := unique j mj
  exact False.elim (ne (a.1.rank_unique (order := .longerFirst) b.1
    (by rw [numeral,numeral,a.2,b.2])))

theorem complete (many : varied xs) :
    Complete (spell (book xs).widths (book xs).depth) (book xs).widths (book xs).depth := by
  have shape := peak (notEmpty xs)
  have full := scaleDown (cap xs) shape.2 (nondegenerate many)
  refine express full shape.1 shape.2 (cap xs) ?_ ?_
  · change (lengths xs).length ≤ 256
    rw [exact_size];exact extent_max _
  · obtain ⟨i,mem,_⟩ := distinct many
    apply live.mpr
    change (lengths xs).length - 1 ∈ events xs
    rw [exact_size,extent,Nat.add_sub_cancel]
    exact (peak (List.ne_nil_of_mem mem)).1

def emit (b : Book) := Dyadic.send (spell b.widths b.depth)

theorem encoded (many : varied xs) :
    BookSpec (book xs) (emit (book xs)) ∧ (emit (book xs)).length ≤ 108 := by
  obtain ⟨word,sz,limit⟩ := Dyadic.send_spec (complete many)
  exact ⟨⟨_,word,complete many⟩,by rw [emit,sz];omega⟩

theorem extend {ls : List Nat} {n b : Nat} (valid : Fits ls b) (le : b ≤ n) :
    Fits ls n := by
  induction n with
  | zero =>
    rw [show 0 = b by omega];exact valid
  | succ n ih =>
    by_cases eq : b = n+1
    · rwa [← eq]
    have below := ih (by omega)
    have absent : n+1 ∉ ls := fun h => by have := below.2 _ h;omega
    refine ⟨?_,fun k m => Nat.le_succ_of_le (below.2 k m)⟩
    rw [used,List.count_eq_zero.mpr absent,Nat.pow_succ]
    have := below.1;omega

theorem bits (b : Book) (xs : Bytes) :
    (Huffman.spell b.alphabet xs).length = bill b.widths (events xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (word .longerFirst b.widths x.toNat ++ Huffman.spell b.alphabet xs).length = _
    rw [List.length_append,book_size,ih]
    rfl

/-- Universal for a single literal tree covering these bytes. Includes trees
    with additional symbols, shorter actual depths and unused Kraft capacity. -/
theorem optimal (rival : Book) (depth : rival.depth ≤ 11)
    (allowed : Supported rival.alphabet xs) :
    (Huffman.spell (book xs).alphabet xs).length ≤ (Huffman.spell rival.alphabet xs).length := by
  rw [bits,bits]
  apply PrefixCode.optimal (by decide : 0 < 11)
    (Nat.le_trans (extent_max xs) (by decide)) (covered xs) (extend rival.ok depth)
  intro i m
  obtain ⟨x,hit,rfl⟩ := List.mem_map.mp m
  exact allowed x hit

end RCompress.Zstd.Huffman.Training
