import RCompress.Formats.Zstd.FSE.Table

/-!
A single comparison bit pays for all future width differences in
one FSE column. The proof uses the layout of a symbol's cells and
the sorted physical states, with no probability model.
-/
namespace RCompress.Zstd.FSE

def penalty (a b : Nat) := if b < a then 1 else 0

theorem penalty_le (a b : Nat) : penalty a b ≤ 1 := by unfold penalty;split <;> omega

namespace Split

variable {p : Split} {i j y z : Nat}

theorem side (live : i < p.count) (hit : (p.span i).Holds y) :
    y < p.cut ↔ p.wide ≤ i := by
  have eq := (span_spec live hit).2
  unfold rank at eq
  split at eq
  next left =>
    exact iff_of_true left (eq ▸ Nat.le_add_right _ _)
  · unfold span at hit
    split at hit
    · omega
    next n =>
      have low : i-p.wide < p.narrow := by unfold count at live;omega
      have cap := Nat.mul_le_mul_right (2^p.log) low
      rw [Nat.succ_mul] at cap
      simp only [Interval.Holds] at hit
      unfold cut at *
      omega

theorem one_step (a : i < p.count) (b : j < p.count)
    (first : (p.span i).Holds y) (second : (p.span j).Holds z) :
    (p.span i).width + penalty i j ≤ (p.span j).width + penalty y z := by
  have left := side a first
  have right := side b second
  have r := (span_spec a first).2
  have s := (span_spec b second).2
  have low : y ≤ z → y < p.cut → z < p.cut → i ≤ j := by
    intro le ly lz
    rw [← r,← s,rank,rank,ite_eq_left ly,ite_eq_left lz]
    exact Nat.add_le_add_left (Nat.div_le_div_right le) _
  have high : y ≤ z → ¬y < p.cut → ¬z < p.cut → i ≤ j := by
    intro le ly lz
    rw [← r,← s,rank,rank,ite_eq_right ly,ite_eq_right lz]
    exact Nat.div_le_div_right (Nat.sub_le_sub_right le _)
  clear r s
  by_cases u : i < p.wide <;> by_cases v : j < p.wide <;>
    simp only [span,u,v,↓reduceIte,penalty] <;>
    (repeat' first | omega | split)

end Split

namespace Table
open Wire

variable {t : Table} {s y z x w : Nat} {bs cs : Bits}

theorem coordinates (ok : t.Layout s) (edge : t.Edge x s y bs) :
    let p := t.split s
    ∃ i, i < p.count ∧ (t.source s)[i]? = some x ∧
      (p.span i).Holds y ∧ bs.length = (p.span i).width := by
  obtain ⟨band,cell,lo,code⟩ := edge
  obtain ⟨fit,rfl⟩ := prefix_iff.mp code
  obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp (source_mem cell)
  have live := (List.getElem?_eq_some_iff.mp idx).choose
  have eq := ok.2.2 i live _ idx
  rw [cell] at eq
  cases eq
  refine ⟨i,?_,idx,?_,high_length ..⟩
  · unfold split
    rw [(Split.geometry ok.1 ok.2.1).1]
    exact live
  · unfold Interval.Holds;omega

theorem ordered {i j : Nat} (left : (t.source s)[i]? = some x)
    (right : (t.source s)[j]? = some w) : penalty x w = penalty i j := by
  obtain ⟨a,eq⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨b,es⟩ := List.getElem?_eq_some_iff.mp right
  have strict : (t.source s).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have compare := List.pairwise_iff_getElem.mp strict
  unfold penalty
  rcases Nat.lt_trichotomy i j with le | same | ge
  · have := compare i j a b le
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  · subst i;rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  · have := compare j i b a ge
    rw [ite_eq_left (by omega),ite_eq_left ge]

theorem gap (ok : t.Layout s) (first : t.Edge x s y bs) (second : t.Edge w s z cs) :
    bs.length + penalty x w ≤ cs.length + penalty y z := by
  obtain ⟨i,ilt,ix,hit,a⟩ := coordinates ok first
  obtain ⟨j,jlt,jw,other,b⟩ := coordinates ok second
  rw [a,b,ordered ix jw]
  exact Split.one_step ilt jlt hit other

end Table
/-- A layout for this symbol, or the special single-cell RLE table. -/
def Ready (t : Table) (s : Nat) := t.Layout s ∨ t = Table.rle s

theorem Ready.gap {t : Table} {s y z x w : Nat} {bs cs : Wire.Bits}
    (ok : Ready t s) (first : t.Edge x s y bs) (second : t.Edge w s z cs) :
    bs.length + penalty x w ≤ cs.length + penalty y z := by
  rcases ok with layout | rfl
  · exact Table.gap layout first second
  · obtain ⟨b,cell,_,field⟩ := first
    have lt := (Array.getElem?_eq_some_iff.mp cell).choose
    have bound : x < 1 := lt
    have zero : x = 0 := by omega
    subst x
    have eq : b = ⟨0,0⟩ := by
      change some (Cell.mk s ⟨0,0⟩) = some ⟨s,b⟩ at cell
      cases cell;rfl
    subst b
    rw [(Wire.prefix_iff.mp field).2,Wire.high_length]
    simp [penalty]

/-- Read the transitions in encoder order. The two paths being
    compared must use the same table and symbol at each step. -/
inductive Trace : Nat → List (Table × Nat) → Nat → Nat → Prop where
  | done (y : Nat) : Trace y [] y 0
  | step {x y last fee : Nat} {t : Table} {s : Nat} {bs : Wire.Bits} {rest} :
    t.Edge x s y bs → Trace x rest last fee → Trace y ((t,s)::rest) last (bs.length+fee)

variable {layers : List (Table × Nat)} {x y z w a b : Nat}

theorem Trace.gap (left : Trace y layers x a) (right : Trace z layers w b)
    (ok : ∀ t ∈ layers, Ready t.1 t.2) :
    a + penalty x w ≤ b + penalty y z := by
  induction left generalizing z w b with
  | done => cases right;exact Nat.le_refl _
  | step first tail ih =>
    cases right with
    | step other more =>
      obtain ⟨ready,later⟩ := List.forall_mem_cons.mp ok
      have before := Ready.gap ready first other
      have after := ih more later
      omega

theorem Trace.ordered (left : Trace y layers x a) (right : Trace z layers w b)
    (ok : ∀ t ∈ layers, Ready t.1 t.2) (ordered : y ≤ z) : a ≤ b ∧ b ≤ a+1 := by
  have le := left.gap right ok
  rw [show penalty y z = 0 by simp [penalty,Nat.not_lt.mpr ordered]] at le
  have := right.gap left ok
  have := penalty_le z y
  omega

end RCompress.Zstd.FSE
