import RCompress.Formats.Brotli.Snapshots.Order.RootRefinement

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

structure SummaryRow where
  masks : List Nat
  tail : Nat
  count : Nat
  deriving BEq, Repr

def summarize (f : Family) : SummaryRow :=
  ⟨f.earlier.map key,key f.terminal,f.terminal.length⟩

/-- Compute directly from a ready band, with one query per page. -/
@[noinline] def collect (b : Row) (len u : Nat) : SummaryRow :=
  let j := Page.amount (8*u) len-1
  ⟨(List.range j).map (Ranges.get b u),Ranges.get b u j,min (8*u) (len-8*u*j)⟩

@[noinline] def SummaryRow.prepare (v : Policy) (n : Nat) (s : SummaryRow) : Bank :=
  let input : Summary := ⟨n,s.masks⟩
  ⟨n,Access.batch v.rates v.hint v.cap input,s.tail,4*s.masks.length+1⟩

theorem compatible (v : Policy) (n : Nat) (f : Family) :
    (summarize f).prepare v n = f.prepare v.rates v.hint v.cap n := by
  simp [summarize,SummaryRow.prepare,Family.prepare,Pages.summarize,Family.prize]

variable {n u : Nat} {xs : List Nat} {b : Row}

theorem recovered (ok : Scope n xs) (h : Band.Ready word xs u b) :
    collect b xs.length u = summarize (family u xs) := by
  have e : Ranges.get b u = fun i => key (Page.chunk xs.toArray (8*u) i) :=
    funext (Ranges.read ok h)
  simp only [collect,summarize,family,List.map_map,Function.comp_def,e,Page.length]

theorem exactBank (v : Policy) (ok : Scope n xs) (h : Band.Ready word xs u b) :
    (collect b xs.length u).prepare v n = (family u xs).prepare v.rates v.hint v.cap n := by
  rw [recovered ok h,compatible]

theorem words (len u : Nat) (b : Row) :
    (collect b len u).masks.length = Page.amount (8*u) len-1 := by simp [collect]

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
