import RCompress.Algorithms.Waves.PreorderPruning

namespace RCompress.LZ.Wave.Preference

variable {α : Type} (g : Preference α)

abbrev Trace (α : Type) := List α × List (α × α)

/-- Instrument the order tests including the asymmetric early exit. -/
def auditPut (x : α) : List α → Trace α
  | [] => ([x],[])
  | y::ys =>
    if g.test y x then (y::ys,[(y,x)])
    else
      let take := g.test x y
      let rest := auditPut x ys
      (if take then rest.1 else y :: rest.1,(y,x)::(x,y)::rest.2)

theorem put_cost (x : α) (ys : List α) :
    (g.auditPut x ys).1 = g.put x ys ∧
    (g.auditPut x ys).2.length = g.comparisons x ys := by
  induction ys with
  | nil => exact ⟨rfl,rfl⟩
  | cons y ys ih =>
    rw [auditPut,put,comparisons]
    split
    · exact ⟨rfl,rfl⟩
    simp only [ih.1,ih.2,List.length_cons,true_and]
    omega

/-- Concatenate tests in insertion order. This diagnostic deliberately
    stores the full comparison sequence. -/
def audit : List α → Trace α
  | [] => ([],[])
  | x::xs =>
    let prior := audit xs
    let here := g.auditPut x prior.1
    (here.1,prior.2 ++ here.2)

theorem report (xs : List α) : (g.audit xs).1 = g.prune xs ∧
    (g.audit xs).2.length = g.cost xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have ⟨out,c⟩ := g.put_cost x (g.prune xs)
    rw [audit,cost,show g.prune (x::xs) = g.put x (g.prune xs) by rfl]
    simp only [ih.1,out,true_and,List.length_append,ih.2,c,Nat.add_comm]

def Agrees (h : Preference α) (calls : List (α × α)) :=
  ∀ pair ∈ calls, g.test pair.1 pair.2 = h.test pair.1 pair.2

variable {g} {h : Preference α}

theorem replayPut {x : α} {ys : List α} (ok : g.Agrees h (g.auditPut x ys).2) :
    g.auditPut x ys = h.auditPut x ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [auditPut] at ok
    rw [auditPut,auditPut]
    split at ok
    next win =>
      rw [ite_eq_left win,ite_eq_left ((ok (y,x) List.mem_cons_self).symm.trans win)]
    next miss =>
      have eq : g.test y x = h.test y x := ok _ List.mem_cons_self
      have eq' : g.test x y = h.test x y := ok _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have tail := ih fun pair mem => ok _ (by simp [mem])
      rw [ite_eq_right miss,← eq,ite_eq_right miss,eq',tail]

theorem replay {xs : List α} (ok : g.Agrees h (g.audit xs).2) :
    g.audit xs = h.audit xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [audit] at ok
    have first := ih fun pair mem => ok _ (List.mem_append.mpr (.inl mem))
    have second : g.auditPut x (g.audit xs).1 = h.auditPut x (g.audit xs).1 :=
      replayPut fun pair mem => ok _ (List.mem_append.mpr (.inr mem))
    rw [audit,audit,second,first]

end RCompress.LZ.Wave.Preference
