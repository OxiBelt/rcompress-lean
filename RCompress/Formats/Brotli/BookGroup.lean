import RCompress.Formats.Brotli.BookBridge

namespace RCompress.Brotli.Bridge
open Wire

def group (n m : Nat) : Nat → Grammar (List Code × List Recipe)
  | 0 => pure ([],[])
  | k+1 => do
    let (c,plan) ← describe n m
    let (cs,plans) ← group n m k
    return (c::cs,plan::plans)

def emitGroup (n : Nat) (ps : List Recipe) := ps.flatMap (Recipe.emit n)
def identifiers (ps : List Recipe) := (ps.map Recipe.slots).sum

variable {k n m : Nat} {xs rest : Bits} {cs : List Code} {ps : List Recipe}

theorem group_iff :
    (∃ ps, (group n m k).run xs = some ((cs,ps),rest)) ↔
      (Grammar.many (prefixCode n) k).run xs = some (cs,rest) ∧
        ∀ c ∈ cs, c.Limited m := by
  induction k generalizing cs xs with
  | zero => cases cs <;> simp [group,Grammar.many]
  | succ k ih =>
    simp only [group,Grammar.many,Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists,
      Grammar.run_pure,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨_,c,p,mid,first,ys,plans,_,later,⟨rfl,rfl⟩,rfl⟩
      obtain ⟨one,lim⟩ := intersection.mp ⟨p,first⟩
      obtain ⟨more,all⟩ := ih.mp ⟨plans,later⟩
      exact ⟨⟨_,_,one,_,_,more,rfl,rfl⟩,List.forall_mem_cons.mpr ⟨lim,all⟩⟩
    · rintro ⟨⟨c,mid,one,ys,_,more,rfl,rfl⟩,caps⟩
      obtain ⟨lim,all⟩ := List.forall_mem_cons.mp caps
      obtain ⟨p,first⟩ := intersection.mpr ⟨one,lim⟩
      obtain ⟨plans,later⟩ := ih.mpr ⟨more,all⟩
      exact ⟨_,_,_,_,first,_,_,_,later,⟨rfl,rfl⟩,rfl⟩

theorem reverse_group (read : (group n m k).run xs = some ((cs,ps),rest)) :
    xs = emitGroup n ps ++ rest ∧ ps.length = k ∧ identifiers ps ≤ 4*k ∧
    ∀ tail, (group m n k).run (emitGroup m ps ++ tail) = some ((cs,ps),tail) := by
  induction k generalizing cs ps xs with
  | zero => cases read; exact ⟨rfl,rfl,Nat.zero_le _,fun _ => rfl⟩
  | succ k ih =>
    simp only [group,Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists,Grammar.run_pure,
      Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨c,p,mid,first,ys,plans,_,later,⟨rfl,rfl⟩,rfl⟩ := read
    obtain ⟨rfl,small,one⟩ := exchange first
    obtain ⟨rfl,len,cap,other⟩ := ih later
    refine ⟨(List.append_assoc ..).symm,by simp [len],?_,?_⟩
    · simp only [identifiers,List.map_cons,List.sum_cons] at *
      omega
    · intro tail
      rw [show emitGroup m (p :: plans) = p.emit m ++ emitGroup m plans from rfl,List.append_assoc]
      simp only [group,Grammar.run_bind,one,Option.bind_some,other,Grammar.run_pure]

theorem group_cost (ps : List Recipe) (n m : Nat) :
    (emitGroup n ps).length + identifiers ps * alphabetBits m =
      (emitGroup m ps).length + identifiers ps * alphabetBits n := by
  induction ps with
  | nil => simp [identifiers,emitGroup]
  | cons p ps ih =>
    have h := emit_cost p n m
    simp only [identifiers,emitGroup,List.flatMap_cons,List.map_cons,
      List.sum_cons,Nat.add_mul,List.length_append] at ih ⊢
    omega

end RCompress.Brotli.Bridge
