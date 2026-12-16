import RCompress.Formats.Zstd.Joint.PriceContext

namespace RCompress.Zstd.Joined.Stored.Compact.Box
open LZ LZ.Wave LZ.Wave.Joint RCompress.Zstd.Quotient

variable {i j r d m : Nat}

theorem transfer (k : Kind) (x : Nat) (fits : d+j ≤ i) (budget : r ≤ j) :
    let s := k.advance (k.code i x) d j
    s.2 + delta k s.1 r = delta k (k.code i x) (d+r) := by
  have ⟨same,paid⟩ := k.consistent x fits
  dsimp only
  rw [same,actual k _ _ _ budget,actual k _ _ _ (by omega),Nat.add_assoc]
  have := k.meter.ordered (Nat.le_add_right x d)
  have := k.meter.ordered (show x+d ≤ x+(d+r) by omega)
  omega

variable {x y : Ledger} {u : Bool} {t : Token} {l c : Nat}

def Aligned (u : Bool) (i : Nat) (x : Ledger) :=
  x.state.prior = i ∧ ∃ literals copies, x.state.key = classify u i literals copies

theorem bump (ok : Aligned u (i+t.size) x) (long : Sized t) (hl : l ≤ i) (hc : c ≤ i/3) :
    let s := deposit u i t x.state.key
    s.2 + due u s.1 l c = due u x.state.key (dl t+l) (ds t+c) := by
  obtain ⟨_,a,b,eq⟩ := ok
  obtain ⟨one,two⟩ := Compact.space i long
  have f := transfer (litKind u) a one hl
  have g := transfer .sequences b two hc
  simp only [deposit,eq,due,classify]
  omega

def extend (u : Bool) (t : Token) (x : Ledger) : Ledger :=
  let s := act u t x.state
  ⟨s.1,()::x.tags,s.2+x.bits⟩

def add (b : Nat) (y : Label) : Label := ⟨y.state,y.bits+b⟩

theorem add_ok {z v : Label} (h : z.le v) (b : Nat) : (add b z).le (add b v) := by
  simp only [Label.le,add] at *;omega

theorem update (ok : Aligned u (i+t.size) x) (long : Sized t) (hl : l ≤ i) (hc : c ≤ i/3)
    (p : Nat) : eval u (extend u t x) l c p =
      let s := move x.state.late t
      let hit := s.1.resolve p
      ⟨hit.1,x.bits + due u x.state.key (dl t+l) (ds t+c) + s.2 +
        8*payload u (dl t) + hit.2⟩ := by
  have eq := bump ok long hl hc
  simp only [extend,act,eval,ok.1,Nat.add_sub_cancel,Quotient.Label.mk.injEq,true_and]
  omega

theorem prepend_literal {b : UInt8} (ok : Aligned u (i+1) x)
    (hl : l ≤ i) (hc : c ≤ i/3) (p : Nat) :
    eval u (extend u (.lit b) x) l c p =
      add (8*payload u 1) (eval u x (l+1) c (p+1)) := by
  rw [update (i := i) ok (by exact Nat.zero_le _) hl hc]
  simp only [add,eval,move,dl,ds,more,Nat.zero_add,Nat.add_zero,Nat.add_comm 1 l,
    Quotient.Label.mk.injEq,true_and]
  omega

end RCompress.Zstd.Joined.Stored.Compact.Box
