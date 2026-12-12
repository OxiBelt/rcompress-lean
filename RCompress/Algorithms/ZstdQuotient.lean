import RCompress.Algorithms.OffsetPrice

/-! Cost transducers for the predefined length tables. Each byte stores
    eight times the next class plus the emitted width. The check below
    looks at every original transition interval independently of how
    the smaller tables were obtained. -/
namespace RCompress.Zstd.Quotient
open RCompress.Zstd.Seq FSE Wire

abbrev Book := Array (Array UInt8)

def ll : Book := #[
  #[4,12,13,5,5,13,5,5,13,5,5,13,5,14,6,30,5,21,5,5,21,5,5,21,13,20,13,14,22,14,22,14,30,30,30,30],
  #[4,20,13,5,5,13,5,5,13,5,5,13,5,14,6,30,5,21,5,5,21,5,5,21,13,20,13,14,22,14,22,14,30,30,30,30],
  #[12,5,21,21,13,21,29,13,29,29,13,29,29,14,6,30,21,29,29,21,29,29,21,29,29,13,21,14,22,14,22,14,30,30,30,30],
  #[20,5,21,21,13,21,29,13,29,29,13,29,29,14,6,30,21,29,29,21,29,29,21,29,29,13,21,14,22,14,22,14,30,30,30,30]]

def ml : Book := #[
  #[6,4,12,5,13,5,5,13,5,14,6,22,14,6,22,14,6,22,14,6,22,22,6,22,22,6,22,22,6,22,22,6,22,6,22,14,22,14,22,14,22,14,22,14,22,14,22,22,22,22,22,22,22],
  #[6,12,20,5,13,5,5,13,5,14,6,22,14,6,22,14,6,22,14,6,22,22,6,22,22,6,22,22,6,22,22,6,22,6,22,14,22,14,22,14,22,14,22,14,22,14,22,22,22,22,22,22,22],
  #[6,20,5,13,21,21,13,21,21,14,6,22,14,6,22,14,6,22,14,6,22,22,6,22,22,6,22,22,6,22,22,6,22,6,22,14,22,14,22,14,22,14,22,14,22,14,22,22,22,22,22,22,22]]

def atCell (t : Book) (group s : Nat) : Nat × Nat :=
  let packed := ((t[group]?.getD #[])[s]?.getD 0).toNat
  (packed/8,packed%8)

def lit (y : Nat) := y/16
def mat (y : Nat) := min 2 (y/16)

def check (cells : Array Cell) (project : Nat → Nat) (book : Book) :=
  (List.range cells.size).all fun i =>
    let c := cells[i]?.getD default
    let b := c.interval
    decide (b.base + 2^b.width ≤ 64) && (List.range 4).all fun r =>
      decide (b.base < 16*r+16 ∧ 16*r < b.base+2^b.width →
        atCell book (project (16*r)) c.symbol = (project i,b.width))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem ll_check : check llTable.cells lit ll = true := by
  rw [ll_appendix]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem ml_check : check mlTable.cells mat ml = true := by
  rw [ml_appendix]
  decide +kernel

theorem faithful {t : Table} {project : Nat → Nat} {book : Book} {x s y : Nat} {bs : Bits}
    (valid : check t.cells project book = true) (stable : ∀ i, project (16*(i/16)) = project i)
    (edge : t.Edge x s y bs) :
    atCell book (project y) s = (project x,bs.length) := by
  obtain ⟨band,cell,lo,bits⟩ := edge
  obtain ⟨fit,field⟩ := prefix_iff.mp bits
  have bound := Array.getElem?_eq_some_iff.mp cell
  have found := List.all_eq_true.mp valid x (List.mem_range.mpr bound.1)
  simp only [cell,Option.getD_some,Bool.and_eq_true,decide_eq_true_eq] at found
  have hi : y/16 < 4 := by omega
  have row := of_decide_eq_true (List.all_eq_true.mp found.2 (y/16) (List.mem_range.mpr hi))
  rw [field,high_length,← stable y]
  exact row (by omega)

theorem readLL {x s y : Nat} {bs : Bits} (edge : llTable.Edge x s y bs) :
    atCell ll (lit y) s = (lit x,bs.length) :=
  faithful ll_check (by intro i;unfold lit;omega) edge

theorem readML {x s y : Nat} {bs : Bits} (edge : mlTable.Edge x s y bs) :
    atCell ml (mat y) s = (mat x,bs.length) :=
  faithful ml_check (by intro i;unfold mat;omega) edge

structure Class where
  ll : Nat
  ml : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def project (y : States) : Class := ⟨lit y.ll,mat y.ml⟩

def applySymbols (s : States) (y : Class) : Class × Nat :=
  let l := atCell ll y.ll s.ll
  let m := atCell ml y.ml s.ml
  (⟨l.1,m.1⟩,l.2 + m.2 + updateBits s.off)

theorem previous_cost {x s y : States} {bs : Bits}
    (hit : previous defaults s y = some (x,bs)) :
    applySymbols s (project y) = (project x,bs.length) := by
  simp only [previous,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨l,bl,left,o,bo,off,m,bm,matchCode,rfl,rfl⟩ := hit
  have a := readLL (Table.linear_sound left)
  have b := readML (Table.linear_sound matchCode)
  simp [applySymbols,project,a,b,of_length off,Nat.add_assoc]

end RCompress.Zstd.Quotient
