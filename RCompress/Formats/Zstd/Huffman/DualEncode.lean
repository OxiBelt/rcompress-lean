import RCompress.Formats.Zstd.Huffman.Header

namespace RCompress.Zstd.Huffman
open Wire FSE

/-- The last two symbols use both current states. Force the first
    pending update to need a positive number of bits, so the empty
    remainder is a genuine termination condition. -/
def finalPair (t : Table) (x y : Nat) : Option (Nat × Nat × Bits) := do
  let i ← (t.source x)[0]?
  let j ← (t.source y)[0]?
  let c ← t.cells[i]?
  if 0 < c.interval.width then return (i,j,[])
  none

def encodeDual (t : Table) : List Nat → Option (Nat × Nat × Bits)
  | [] | [_] => none
  | [x,y] => finalPair t x y
  | x :: y :: z :: ws => do
    let (j,k,tail) ← encodeDual t (y :: z :: ws)
    let (i,bits) ← t.linear x k
    return (i,j,bits ++ tail)

def writeDuo (t : Table) (ws : List Nat) : Option Bytes := do
  let (i,j,bits) ← encodeDual t ws
  return Reverse.finish (high t.log i ++ high t.log j ++ bits)

variable {t : Table} {i j x y : Nat} {bs : Bits} {ws : List Nat} {xs : Bytes}

theorem source_symbol (hit : (t.source x)[0]? = some i) :
    ∃ b, t.cells[i]? = some ⟨x,b⟩ := by
  have e := (List.mem_filter.mp (List.mem_of_getElem? hit)).2
  cases atI : t.cells[i]? with
  | none => simp [atI] at e
  | some c =>
    obtain ⟨a,b⟩ := c
    simp [atI] at e
    subst a
    exact ⟨_,rfl⟩

theorem final_spec (got : finalPair t x y = some (i,j,bs)) : Dual t i j bs [x,y] := by
  obtain ⟨_,l,got'⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨_,r,got''⟩ := Option.bind_eq_some_iff.mp got'
  obtain ⟨_,c,more⟩ := Option.bind_eq_some_iff.mp got''
  obtain ⟨a,idx⟩ := source_symbol l
  obtain ⟨b,jdx⟩ := source_symbol r
  rw [idx] at c
  cases c
  split at more
  next pos => cases more; exact .final idx jdx pos
  next => contradiction

theorem encodeDual_spec (e : encodeDual t ws = some (i,j,bs)) : Dual t i j bs ws := by
  induction ws using encodeDual.induct generalizing i j bs with
  | case1 | case2 => contradiction
  | case3 => exact final_spec e
  | case4 x y z ws ih =>
    rw [encodeDual] at e
    obtain ⟨⟨_,_,_⟩,tail,run⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨⟨_,_⟩,head,done⟩ := Option.bind_eq_some_iff.mp run
    cases done
    exact .next (Table.linear_sound head) (ih tail)

theorem Dual.states (ok : Dual t i j bs ws) : i < t.cells.size ∧ j < t.cells.size := by
  induction ok with
  | final one two _ =>
    exact ⟨(Array.getElem?_eq_some_iff.mp one).choose, (Array.getElem?_eq_some_iff.mp two).choose⟩
  | next head _ ih =>
    obtain ⟨_,atI,_⟩ := head
    exact ⟨(Array.getElem?_eq_some_iff.mp atI).choose,ih.1⟩

theorem writeDuo_spec (size : t.cells.size = 2^t.log) (lim : ws.length ≤ 255)
    (e : writeDuo t ws = some xs) : DuoPayload t ws xs := by
  obtain ⟨⟨a,b,data⟩,emit,done⟩ := Option.bind_eq_some_iff.mp e
  cases done
  have ok := encodeDual_spec emit
  have reach := ok.states
  rw [size] at reach
  exact ⟨lim,a,b,_,_,data,prefix_iff.mpr ⟨reach.1,rfl⟩,prefix_iff.mpr ⟨reach.2,rfl⟩,ok,rfl⟩

theorem first_cell (ok : t.Layout x) :
    ∃ i b, (t.source x)[0]? = some i ∧ t.cells[i]? = some ⟨x,b⟩ ∧ 0 < b.width := by
  have hit := List.getElem?_eq_getElem ok.1
  refine ⟨_,_,hit,ok.2.2 0 ok.1 _ hit,?_⟩
  have w : 0 < (t.split x).wide := by
    unfold Table.split Split.normalized
    simp only
    have := Nat.lt_log2_self (n := (t.source x).length)
    omega
  rw [Split.span,ite_eq_left w]
  exact Nat.zero_lt_succ _

theorem dual_exists (long : 2 ≤ ws.length) (active : ∀ x ∈ ws, t.Layout x)
    (size : t.cells.size = 2^t.log) : ∃ z, encodeDual t ws = some z := by
  induction ws using encodeDual.induct with
  | case1 | case2 => simp at long
  | case3 x y =>
    obtain ⟨a,_,first,cell,pos⟩ := first_cell (active x (by simp))
    obtain ⟨b,_,second,_⟩ := first_cell (active y (by simp))
    exact ⟨(a,b,[]),by simp [encodeDual,finalPair,first,second,cell,pos]⟩
  | case4 x y z ws ih =>
    obtain ⟨⟨j,k,bits⟩,tail⟩ := ih (by simp) (fun _ hx => active _ (List.mem_cons_of_mem _ hx))
    have bound := (encodeDual_spec tail).states.2
    rw [size] at bound
    have ok := active x (by simp)
    obtain ⟨_,_,eq,_⟩ := Table.index_exists ok bound
    rw [Table.index_eq_linear ok bound] at eq
    simp only [encodeDual,tail,Option.bind_eq_bind,Option.bind_some,eq,Option.pure_def]
    exact ⟨_,rfl⟩

def compressedWeights (d : Description) (ws : List Nat) : Option Bytes := do
  let data ← writeDuo (build d.log d.weights) ws
  let bytes := d.bytes ++ data
  if bytes.length < 128 then some (little 1 bytes.length ++ bytes) else none

theorem compressed_spec {d : Description} (valid : d.Valid 6 12) (lim : ws.length ≤ 255)
    (got : compressedWeights d ws = some xs) : WeightSpec ws xs := by
  obtain ⟨data,enc,more⟩ := Option.bind_eq_some_iff.mp got
  dsimp only at more
  split at more
  next lt =>
    cases more
    exact .compressed lt (leField_iff.mpr ⟨by omega,rfl⟩) rfl valid.emits
      (writeDuo_spec (build_size ..) lim enc)
  next => contradiction

end RCompress.Zstd.Huffman
