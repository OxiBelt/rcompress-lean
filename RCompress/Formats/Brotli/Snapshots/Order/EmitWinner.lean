import RCompress.Formats.Brotli.Snapshots.Order.RollingMinimum

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

open Palette

def propose (h : Filter) (v : Policy) (us : List Nat) (base vs : List UInt64) :=
  sweep h v base.length (ranks base vs) us

def emit (base vs : List UInt64) (a : Proposal) :=
  Page.Ends.table a.unit (arrange base a.order) vs

def make (h : Filter) (v : Policy) (us : List Nat) (base vs : List UInt64) :=
  emit base vs (propose h v us base vs).best

variable (h : Filter) (v : Policy) (us : List Nat) {base vs : List UInt64}

def Eligible (base vs : List UInt64) :=
  Represents base vs ∧ base.length ≤ 16 ∧ vs.length ≤ 32768

theorem scope (ok : Eligible base vs) : Scope base.length (ranks base vs) :=
  ⟨into ok.1,ok.2.1,by simpa [ranks] using ok.2.2⟩

theorem valid (ok : Eligible base vs) :
    let a := (propose h v us base vs).best
    a.Accurate base.length (ranks base vs) ∧ a.unit ∈ 0::us :=
  outcome h v (scope ok) (a := { best := plain _ _ }) (start (into ok.1)) us

theorem retrieve (ok : Eligible base vs) (i : Nat) :
    (make h v us base vs).lookup i = vs[i]? :=
  Page.Ends.recovered (mapped ok.1 (valid h v us ok).1.1) _ _

theorem charged (ok : Eligible base vs) :
    (make h v us base vs).bytes =
      (propose h v us base vs).best.bytes + Page.charge (base.map UInt64.toNat) := by
  have a := (valid h v us ok).1
  rw [make,emit,priced ok.1 a.1,a.2]

theorem baseBound (ok : Eligible base vs) {other : List UInt64} (legal : Represents other vs) :
    (make h v us base vs).bytes ≤ (Page.Ends.table 0 other vs).bytes := by
  apply Nat.le_trans _ ((oneTable ok.1).2 other legal)
  rw [charged h v us ok,Page.Ends.stored]
  apply Nat.add_le_add_right
  simp only [Page.Ends.quote,↓reduceIte]
  exact falls h v (a := { best := plain base.length (ranks base vs) }) us

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
