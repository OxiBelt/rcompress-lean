import RCompress.Formats.Brotli.Snapshots.Order.MaskOffers

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

def SummaryRow.lower (s : SummaryRow) (n u : Nat) : Nat :=
  let w := fun m => bits (cardinal n m)
  let p : Point := ⟨(s.masks.map w).sum,w s.tail⟩
  p.bytes u s.count (s.masks.length+1)

theorem lowerEq (f : Family) (n u : Nat) :
    (summarize f).lower n u = estimate n u f := by
  simp only [SummaryRow.lower,summarize,List.map_map,List.length_map,estimate,
    Prune.floor,Prune.demand,Function.comp_def,Family.pages]
  rfl

inductive Gather
  | delayed
  | immediate
  deriving Repr, BEq

/-- No input-ordinal argument. Both branches depend only on the range masks and scalars. -/
@[noinline] def check (g : Gather) (v : Policy) (n len u : Nat) (b : Row) (inc : Nat) : Event :=
  if live u len then
    match g with
    | .delayed =>
      if inc ≤ charge b n len u then .rejected else .tried (trial v n len u b)
    | .immediate =>
      let s := collect b len u
      if inc ≤ s.lower n u then .rejected else .tried (price v n u s)
  else .outside

variable {n u : Nat} {xs : List Nat} {b : Row}

theorem agrees (g : Gather) (v : Policy) (ok : Scope n xs) (h : Band.Ready word xs u b)
    (inc : Nat) :
    Scored.check g v n xs.length u b inc = Prune.check independent v n xs u inc := by
  have pos := Nat.lt_of_lt_of_le (monotoneWidth h.1).1 h.1.1
  cases g with
  | delayed =>
    simp only [Scored.check,Prune.check,independent,compiled v ok h,exactPrice ok h]
    rfl
  | immediate =>
    simp only [Scored.check,Prune.check,independent,recovered ok h,lowerEq,
      sufficient v (Tail.valid pos ok.valid) (Tail.ready pos ok.rows) ok.labels (short u xs)]
    rfl

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
