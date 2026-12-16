import RCompress.Formats.Zstd.Joint.PriceShift

namespace RCompress.Zstd.Joined.Stored.Compact.Box
open LZ RCompress.Zstd.Quotient RCompress.Zstd.Seq Wire

/-- The literal pool is charged separately. The terminal match
    initializes the entropy stream without paying an update. -/
def includeCopy (q : Sequence) (last : Bool) (z : Label) : Label :=
  let next := applySymbols (codes q) z.state
  ⟨next.1,z.bits+extra q+(if last then 0 else next.2)⟩

theorem monotone {a b : Label} {q : Sequence} {last : Bool}
    (va : a.state.Valid) (vb : b.state.Valid) (valid : Defaultable q)
    (terminal : last → a.state = b.state) (low : a.le b) :
    (includeCopy q last a).le (includeCopy q last b) := by
  cases last
  · have h := Label.push_monotone va vb valid low
    simp only [Label.le,Label.push,includeCopy,Bool.false_eq_true,ite_false] at h ⊢
    omega
  · simp only [Label.le,includeCopy,ite_true,terminal rfl,gap,FSE.penalty,Nat.lt_irrefl,ite_false] at low ⊢
    omega

variable {i l c p d n : Nat} {x y : Ledger} {u : Bool}

theorem prepend_copy (ok : Aligned u (i+n) x) (long : 3 ≤ n)
    (hl : l ≤ i) (hc : c ≤ i/3) (d p : Nat) :
    eval u (extend u (.copy d n) x) l c p =
      includeCopy ⟨p,d+3,n⟩ x.state.late.done (eval u x l (c+1) 0) := by
  rw [update (i := i) ok (show Sized (.copy d n) from long) hl hc]
  have free : payload u 0 = 0 := by cases u <;> rfl
  simp only [move,takeMatch,Late.resolve,dl,ds,free,Nat.zero_add,includeCopy,
    applySymbols,codes,extra,eval,Nat.add_comm 1 c,Label.mk.injEq,true_and]
  cases x.state.late.done <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem raw_class (z : Ledger) (u : Bool) (l c : Nat) (raw : z.state.late.done) :
    (eval u z l c 0).state = project zero := by
  unfold eval
  cases eq : z.state.late <;> rw [eq] at raw
  · rfl
  · contradiction

theorem lifted (one : Aligned u (i+n) x) (two : Aligned u (i+n) y)
    (vx : (x.state.late.resolve 0).1.Valid) (vy : (y.state.late.resolve 0).1.Valid)
    (long : 3 ≤ n) (active : Defaultable ⟨p,d+3,n⟩) (hl : l ≤ i) (hc : c ≤ i/3)
    (same : x.state.late.done = y.state.late.done)
    (old : (eval u x l (c+1) 0).le (eval u y l (c+1) 0)) :
    (eval u (extend u (.copy d n) x) l c p).le
      (eval u (extend u (.copy d n) y) l c p) := by
  rw [prepend_copy one long hl hc,prepend_copy two long hl hc,same]
  exact monotone vx vy active
    (fun last => (raw_class x _ _ _ (same.trans last)).trans (raw_class y _ _ _ last).symm) old

end RCompress.Zstd.Joined.Stored.Compact.Box
