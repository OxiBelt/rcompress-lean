import RCompress.Formats.Brotli.BookGroup
import RCompress.Formats.Brotli.ModeControl

namespace RCompress.Brotli.Bridge
open Wire

structure Transfer where
  base : Control
  fixed : Bits
  books : List Code
  plans : List Recipe

def Transfer.coder (p : Transfer) (b : Bool) := p.base.build b p.books
def Transfer.state (p : Transfer) (b : Bool) := (p.base.categories,p.coder b)
def Transfer.wire (p : Transfer) (b : Bool) := p.fixed ++ emitGroup (p.base.layout.count b) p.plans
def Transfer.growth (p : Transfer) := identifiers p.plans * p.base.layout.extra

def Transfer.Sound (p : Transfer) :=
  p.base.layout.Valid ∧ 1 ≤ p.base.arity ∧ p.base.arity ≤ 256 ∧
  identifiers p.plans ≤ 4*p.base.arity ∧
  ∀ c ∈ p.books, c.Limited (p.base.layout.count false)

/-- Test the original decoder state independently of the transport. -/
def FitsOrdinary (c : Coding) :=
  ∀ code ∈ c.distances.toList, code.Limited ({c.params with large := false}).alphabet

def scan (b : Bool) : Grammar Transfer := do
  let (h,raw) ← control.verbatim
  let (cs,plans) ← group (h.layout.count b) (h.layout.count (!b)) h.arity
  return ⟨h,raw,cs,plans⟩

variable {b : Bool} {p : Transfer} {xs rest : Bits} {out : Categories × Coding}

theorem separate :
    (scan b).run xs = some (p,rest) ↔ control.accepts p.base p.fixed ∧
    ∃ tail, xs = p.fixed ++ tail ∧
      (group (p.base.layout.count b) (p.base.layout.count (!b)) p.base.arity).run
        tail = some ((p.books,p.plans),rest) := by
  simp only [scan,Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists,Grammar.verbatim_iff,
    Grammar.run_pure,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,⟨ok,rfl⟩,_,_,_,yes,rfl,rfl⟩
    exact ⟨ok,_,rfl,yes⟩
  · rintro ⟨ok,_,rfl,read⟩
    exact ⟨_,_,_,⟨ok,rfl⟩,_,_,_,read,rfl,rfl⟩

theorem properties (read : (scan b).run xs = some (p,rest)) :
    p.Sound ∧ (coding b).run xs = some (p.state b,rest) ∧
    xs = p.wire b ++ rest ∧ ∀ tail, (scan (!b)).run (p.wire (!b) ++ tail) = some (p,tail) := by
  obtain ⟨ok,mid,rfl,grouped⟩ := separate.mp read
  have front := control.run_append ok mid
  obtain ⟨valid,lo,hi⟩ := control_ok front
  obtain ⟨first,other⟩ := group_iff.mp ⟨_,grouped⟩
  have origin := Narrow.bounded_list first
  have fits : ∀ c ∈ p.books, c.Limited (p.base.layout.count false) := by
    cases b
    · exact origin
    · exact other
  obtain ⟨eq,_,price,reverse⟩ := reverse_group grouped
  refine ⟨⟨valid,lo,hi,price,fits⟩,(factor_iff b).mpr ⟨_,_,_,front,first,?_,rfl⟩,?_,?_⟩
  · exact List.all_eq_true.mpr fun c hit => Layout.approved valid (fits c hit) b
  · rw [eq,Transfer.wire,List.append_assoc]
  · intro tail
    apply separate.mpr
    refine ⟨ok,_,(List.append_assoc ..),?_⟩
    rw [Bool.not_not]
    exact reverse tail

theorem exact :
    (∃ p, (scan b).run xs = some (p,rest) ∧ out = p.state b) ↔
      (coding b).run xs = some (out,rest) ∧ FitsOrdinary out.2 := by
  constructor
  · rintro ⟨p,yes,rfl⟩
    obtain ⟨ok,read,_⟩ := properties yes
    refine ⟨read,?_⟩
    simpa only [FitsOrdinary,Transfer.state,Transfer.coder,Control.build,List.toList_toArray,Layout.count,Layout.params]
      using ok.2.2.2.2
  · rintro ⟨read,support⟩
    obtain ⟨h,mid,cs,head,books,_,rfl⟩ := (factor_iff b).mp read
    obtain ⟨raw,accept,rfl⟩ := (control.run_iff ..).mp head
    have ok := (control_ok head).1
    have small : ∀ c ∈ cs, c.Limited (h.layout.count false) := by
      simpa only [FitsOrdinary,Control.build,List.toList_toArray,Layout.count,Layout.params] using support
    have fits : ∀ c ∈ cs, c.Limited (h.layout.count (!b)) := by
      intro c mem i live
      exact (Layout.both ok (small c mem i live) (!b)).1
    obtain ⟨plans,readAll⟩ := group_iff.mpr ⟨books,fits⟩
    exact ⟨⟨h,raw,cs,plans⟩,separate.mpr ⟨accept,_,rfl,readAll⟩,rfl⟩

theorem cost (ok : p.Sound) :
    (p.wire true).length = (p.wire false).length + p.growth ∧ p.growth ≤ 2048 := by
  have same := group_cost p.plans (p.base.layout.count true) (p.base.layout.count false)
  obtain ⟨w,_,extra⟩ := Layout.price ok.1
  unfold Layout.width at w
  rw [w,Nat.mul_add] at same
  have room : identifiers p.plans ≤ 1024 := Nat.le_trans ok.2.2.2.1
    (Nat.mul_le_mul_left 4 ok.2.2.1)
  refine ⟨?_,Nat.mul_le_mul room extra⟩
  simp only [Transfer.wire,Transfer.growth,List.length_append]
  omega

end RCompress.Brotli.Bridge
