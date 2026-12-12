import RCompress.Formats.Zstd.FSE.Intervals

namespace RCompress.Zstd.FSE
open Wire

structure Cell where
  symbol : Nat
  interval : Interval
  deriving Repr, Inhabited, DecidableEq, BEq

structure Table where
  log : Nat
  cells : Array Cell
  deriving Repr, Inhabited, DecidableEq, BEq

namespace Table

def rle (symbol : Nat) : Table := ⟨0, #[⟨symbol,⟨0,0⟩⟩]⟩

/-- One logical FSE transition written in decoder consumption order. -/
def Edge (t : Table) (state sym next : Nat) (bits : Bits) : Prop :=
  ∃ band, t.cells[state]? = some ⟨sym,band⟩ ∧
    band.base ≤ next ∧ Prefix band.width (next-band.base) bits

def step (t : Table) (state : Nat) (bs : Bits) : Option (Nat × Nat × Bits) := do
  let c ← t.cells[state]?
  let (extra, rest) ← readHigh c.interval.width bs
  return (c.symbol, c.interval.base + extra, rest)

theorem step_exact {t : Table} {state sym next : Nat} {bs rest : Bits} :
    t.step state bs = some (sym,next,rest) ↔
      ∃ front, t.Edge state sym next front ∧ bs = front ++ rest := by
  constructor
  · intro run
    obtain ⟨⟨s,b⟩, cell, got⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨v,tail⟩, val, e⟩ := Option.bind_eq_some_iff.mp got
    cases e
    obtain ⟨front, p, eq⟩ := (readHigh_exact _ _ _ _).mp val
    exact ⟨front,⟨b,cell,Nat.le_add_right .., by simpa using p⟩,eq⟩
  · rintro ⟨front,⟨b,cell,le,p⟩,rfl⟩
    obtain ⟨fit,rfl⟩ := prefix_iff.mp p
    simp [step,cell,readHigh_emit fit,Nat.add_sub_of_le le]

def source (t : Table) (sym : Nat) : List Nat :=
  (List.range t.cells.size).filter fun i => (t.cells[i]?.map Cell.symbol) == some sym

def split (t : Table) (sym : Nat) := Split.normalized t.log (t.source sym).length

/-- Build a compact reverse index once per active symbol. -/
structure Index where
  states : Array Nat
  partition : Split
  deriving Repr, Inhabited

def index (t : Table) (sym : Nat) : Index := ⟨(t.source sym).toArray,t.split sym⟩

/-- Share the source pass when constructing both index components. -/
def compileOne (t : Table) (sym : Nat) : Index :=
  let slots := t.source sym
  ⟨slots.toArray, Split.normalized t.log slots.length⟩

theorem compileOne_eq (t : Table) (sym : Nat) : t.compileOne sym = t.index sym := rfl

def Index.lookup (idx : Index) (y : Nat) : Option (Nat × Bits) := do
  let rank := idx.partition.rank y
  let x ← idx.states[rank]?
  let band := idx.partition.span rank
  return (x, high band.width (y-band.base))

/-- For comparison, search all cells for a successor interval. -/
def matchesAt (t : Table) (sym y i : Nat) : Bool :=
  match t.cells[i]? with
  | none => false
  | some c => decide (c.symbol = sym ∧ c.interval.Holds y)

def linear (t : Table) (sym y : Nat) : Option (Nat × Bits) := do
  let x ← (List.range t.cells.size).find? (t.matchesAt sym y)
  let c ← t.cells[x]?
  return (x, high c.interval.width (y-c.interval.base))

/-- The reverse index only assumes a verified allocation of intervals.
    No particular physical ordering of other symbols is needed. -/
def Layout (t : Table) (sym : Nat) : Prop :=
  let states := t.source sym
  0 < states.length ∧ states.length < 2^t.log ∧
  ∀ i, i < states.length → ∀ state, states[i]? = some state →
    t.cells[state]? = some ⟨sym, (t.split sym).span i⟩

def checkLayout (t : Table) (sym : Nat) : Bool :=
  let states := t.source sym
  decide (0 < states.length ∧ states.length < 2^t.log) &&
  (List.range states.length).all fun i =>
    match states[i]? with
    | none => false
    | some x => decide (t.cells[x]? = some ⟨sym,(t.split sym).span i⟩)

variable {t : Table} {x sym y : Nat} {bits : Bits}

theorem layout_iff : t.checkLayout sym = true ↔ t.Layout sym := by
  simp only [checkLayout, Layout, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨⟨pos,lt⟩,check⟩
    refine ⟨pos,lt,?_⟩
    intro i hi state atI
    simpa [atI] using check i hi
  · rintro ⟨pos,lt,check⟩
    refine ⟨⟨pos,lt⟩,?_⟩
    intro i hi
    rw [List.getElem?_eq_getElem hi]
    simp only [decide_eq_true_eq]
    exact check i hi _ (List.getElem?_eq_getElem hi)

theorem source_mem {b : Interval} (cell : t.cells[x]? = some ⟨sym,b⟩) :
    x ∈ t.source sym := by
  have bound := (Array.getElem?_eq_some_iff.mp cell).choose
  exact List.mem_filter.mpr ⟨List.mem_range.mpr bound, by simp [cell]⟩

theorem index_exists (ok : t.Layout sym) (bound : y < 2^t.log) :
    ∃ x bits, (t.index sym).lookup y = some (x,bits) ∧ t.Edge x sym y bits := by
  let p := t.split sym
  let i := p.rank y
  obtain ⟨hi,holds⟩ :=
    (Split.normalized_inverse ok.1 ok.2.1 i y).mpr ⟨bound,rfl⟩
  have atI := List.getElem?_eq_getElem hi
  have cell := ok.2.2 i hi _ atI
  have valid : (p.span i).Holds y := holds
  refine ⟨_, high (p.span i).width (y-(p.span i).base), ?_, ⟨_,cell,valid.1,?_⟩⟩
  · change (do
      let state ← (t.source sym).toArray[i]?
      pure (state, high (p.span i).width (y-(p.span i).base))) = _
    rw [List.getElem?_toArray, atI]
    rfl
  · apply prefix_iff.mpr
    exact ⟨by unfold Interval.Holds at valid; unfold p at valid; omega,rfl⟩

theorem index_unique (ok : t.Layout sym) (edge : t.Edge x sym y bits) :
    (t.index sym).lookup y = some (x,bits) := by
  obtain ⟨band,cell,low,pref⟩ := edge
  obtain ⟨fit,rfl⟩ := prefix_iff.mp pref
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp (source_mem cell)
  have hi := (List.getElem?_eq_some_iff.mp atI).choose
  have eq := ok.2.2 i hi _ atI
  rw [cell] at eq
  cases eq
  have holds : ((t.split sym).span i).Holds y := by unfold Interval.Holds; omega
  have rank := ((Split.normalized_inverse ok.1 ok.2.1 i y).mp ⟨hi,holds⟩).2
  change (t.split sym).rank y = i at rank
  simp [index, Index.lookup, rank, atI]

theorem linear_sound (got : t.linear sym y = some (x,bits)) : t.Edge x sym y bits := by
  obtain ⟨i,found,run⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨⟨s,b⟩,cell,done⟩ := Option.bind_eq_some_iff.mp run
  cases done
  have e := List.find?_some found
  simp [matchesAt,cell] at e
  obtain ⟨rfl,lo,hi⟩ := e
  exact ⟨b,cell,lo,prefix_iff.mpr ⟨by omega,rfl⟩⟩

theorem index_eq_linear (ok : t.Layout sym) (bound : y < 2^t.log) :
    (t.index sym).lookup y = t.linear sym y := by
  obtain ⟨i,_,_,b,cell,lo,pref⟩ := index_exists ok bound
  have fit := (prefix_iff.mp pref).1
  have member := List.mem_range.mpr (Array.getElem?_eq_some_iff.mp cell).choose
  have hit : t.matchesAt sym y i = true := by simp [matchesAt, cell, Interval.Holds, lo]; omega
  have existsHit := List.find?_isSome.mpr ⟨i,member,hit⟩
  cases found : (List.range t.cells.size).find? (t.matchesAt sym y) with
  | none => simp [found] at existsHit
  | some j =>
    have access := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have result : t.linear sym y = some (j,high t.cells[j].interval.width
        (y-t.cells[j].interval.base)) := by
      simp [linear,found,Array.getElem?_eq_getElem access]
    rw [result]
    exact index_unique ok (linear_sound result)

end Table
end RCompress.Zstd.FSE
