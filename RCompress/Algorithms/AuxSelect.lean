import RCompress.Formats.Brotli.AuxSingle

namespace RCompress.Brotli.Run.Aux
open Wire PrefixCode

def quote (c : Code) (ds : List Nat) : Prices :=
  match c with
  | .single i => one i
  | .regular _ => regular ds

def candidates (bs : List Piece) := singletons bs ++ regulars bs
def choose (bs : List Piece) := (candidates bs).minOn? Offer.price

def Quoted (bs : List Piece) (o : Offer) (c : Code) :=
  o.skip ∈ skips ∧ buildCL o.skip o.es = some c ∧
  (lengthCode o.skip).run (fields o.es) = some (c,[]) ∧
  Known c (quote c o.ds) ∧
  ∃ n, total (quote c o.ds) bs = some n ∧ o.price = 2+(fields o.es).length+n

variable {s n : Nat} {es : List Nat} {bs : List Piece} {o : Offer} {c : Code} {a : Alphabet}

theorem regular_info (fit : s+es.length ≤ 18) (small : Small es)
    (built : buildCL s es = some (.regular a)) :
    area es = 32 ∧ Known (.regular a) (regular (List.replicate s 0 ++ es)) := by
  unfold buildCL at built
  dsimp only at built
  split at built
  · split at built <;> cases built
  next =>
    obtain ⟨good,full,e⟩ := complete_inv built
    have same := (occupancy fit small).2
    cases e
    refine ⟨same.symm.trans full,?_⟩
    let ws := placeLengths (List.replicate s 0 ++ es)
    intro i k
    change posted (width ws i) = some k ↔ 0 < width ws i ∧
      k = (word .shorterFirst ws i).length
    rw [book_size]
    by_cases eq : width ws i = 0
    · simp [posted,eq]
    · simp [posted,eq,Nat.pos_of_ne_zero eq,eq_comm]

theorem known (fit : s+es.length ≤ 18) (small : Small es)
    (built : buildCL s es = some c) : Known c (quote c (List.replicate s 0 ++ es)) := by
  cases c with
  | single i => exact one_known i
  | regular a => exact (regular_info fit small built).2

theorem regular_quoted (ok : Regular bs o) (closed : Closed o.es) : ∃ c, Quoted bs o c := by
  obtain ⟨hit,len,small,full,n,pay,eq⟩ := ok
  have fit : o.skip+o.es.length ≤ 18 := by have := skip_size hit;omega
  obtain ⟨c,built,active⟩ := layout fit small full
  have read := read_fields (k := 32) len small (.inl ⟨full,closed⟩) []
  rw [List.append_nil] at read
  have yes : (lengthCode o.skip).run (fields o.es) = some (c,[]) := by
    simp only [lengthCode,Grammar.run_bind,read,Option.bind_some,Grammar.requireSome,
      built,Grammar.run_pure]
  have same : quote c o.ds = regular o.ds := by
    cases c with
    | regular a => rfl
    | single i =>
      have h := (active i 0).mpr ⟨rfl,rfl⟩
      unfold regular posted at h
      split at h
      · contradiction
      next ne => exact False.elim (ne (Option.some.inj h))
  refine ⟨c,hit,built,yes,?_,n,?_,eq⟩
  · rw [same];exact active
  · rw [same];exact pay

theorem single_quoted (hit : o ∈ singletons bs) : ∃ c, Quoted bs o c := by
  obtain ⟨i,low,found⟩ := List.mem_filterMap.mp hit
  obtain ⟨n,paid,bill⟩ := Option.bind_eq_some_iff.mp found
  cases bill
  have fit := List.mem_range.mp low
  obtain ⟨same,read⟩ := one_read fit
  exact ⟨_,bypass_ok i,same,read,one_known i,n,paid,by dsimp only;rw [(one_live fit).2.2]⟩

theorem quoted (ok : Good bs) (hit : o ∈ candidates bs) : ∃ c, Quoted bs o c := by
  rcases List.mem_append.mp hit with single|multi
  · exact single_quoted single
  · exact (possible ok multi).elim regular_quoted

theorem cover (ok : Good bs) (mode : s ∈ skips) (fit : s+es.length ≤ 18)
    (small : Small es) (built : buildCL s es = some c)
    (priced : total (quote c (List.replicate s 0 ++ es)) bs = some n) :
    ∃ y ∈ candidates bs, y.price ≤ 2+(fields es).length+n := by
  cases c with
  | single i =>
    obtain ⟨y,hit,bound⟩ := single_win mode built priced
    exact ⟨y,List.mem_append_left _ hit,bound⟩
  | regular a =>
    have full := (regular_info fit small built).1
    obtain ⟨y,hit,bound⟩ := covers ok (o := ⟨s,es,2+(fields es).length+n⟩)
      ⟨mode,show es.length ≤ 18-s by omega,small,full,n,priced,rfl⟩
    exact ⟨y,List.mem_append_right _ hit,bound⟩

end RCompress.Brotli.Run.Aux
