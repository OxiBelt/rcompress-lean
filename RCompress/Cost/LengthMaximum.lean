import RCompress.Cost.FieldMaximum

namespace RCompress.Brotli.Limit
open Wire Run PrefixCode

def Short (c : Code) (k : Nat) := ∀ i, (c.word i).length ≤ k

def HasRun (r : Repetition) := r.amount = 0 ∨ 3 ≤ r.amount

theorem increment (op : Op) (r : Repetition) (real : HasRun r) :
    HasRun (op.effect r).next ∧ 5+extraBits op.symbol ≤ 5*(op.effect r).count := by
  have count : old r op.symbol = 0 ∨ 3 ≤ old r op.symbol := by
    unfold old;split
    · exact real
    · exact .inl rfl
  simp only [HasRun,Op.effect,extend,radix,extraBits]
  repeat' first | omega | dsimp only | split

variable {c : Code} {k : Nat} {ops : List Op} {es ws : List Nat} {r t : Repetition}

theorem price (width : Short c 5) (real : HasRun r) (prog : Expands r ops ws t) :
    (encode c ops).length ≤ 5*ws.length := by
  induction prog with
  | nil => exact Nat.le_refl _
  | @cons r t a ops ws valid fit run ih =>
    obtain ⟨next,le⟩ := increment a r real
    have rest := ih next
    have head := width a.symbol
    rw [encode,List.flatMap_cons,List.length_append,Op.wire,List.length_append,
      low_length,← encode,List.length_append,List.length_replicate]
    omega

theorem single (i : Nat) (prog : Expands r ops ws t) :
    (encode (.single i) ops).length ≤ 3*ws.length := by
  induction prog with
  | nil => exact Nat.le_refl _
  | @cons r t a ops ws valid fit run ih =>
    have bound : extraBits a.symbol ≤ 3 := by unfold extraBits;split <;> first | omega | split <;> omega
    have step : 0 < (a.effect r).count := positive ..
    rw [encode,List.flatMap_cons,List.length_append,Op.wire,List.length_append,Code.word,
      List.length_nil,low_length,← encode,List.length_append,List.length_replicate]
    omega

theorem aux {xs rest : Bits} {n : Nat} (yes : 0 < n)
    (read : (complex n k).run xs = some (c,rest)) (skip : k ≤ 3) :
    xs.length ≤ 70+5*n+rest.length ∧ Short c 15 := by
  rw [complex,Grammar.run_bind] at read
  obtain ⟨⟨tree,bits⟩,head,more⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨fields,size,valid,built,rfl⟩ := length_inverse head
  dsimp only at more
  rw [Grammar.run_bind] at more
  obtain ⟨⟨ds,suffix⟩,body,done⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨complete,rfl⟩ := require done
  obtain ⟨good,_,rfl⟩ := complete_inv complete
  obtain ⟨bound,ops,finish,path,_,rfl⟩ := inverse body
  have small : Aux.Small fields := fun i mem => Nat.lt_succ_of_le (valid i mem)
  refine ⟨?_,size_cap good⟩
  rw [List.length_append,List.length_append]
  cases tree with
  | single i =>
    have := single i path
    have := (extreme small).1
    omega
  | regular a =>
    have full := (Aux.regular_info (by omega) small built).1
    have fee := seventy small (by omega) full
    have limited : Short (.regular a) 5 := by
      unfold buildCL at built;dsimp only at built
      split at built
      · split at built <;> cases built
      obtain ⟨f,_,e⟩ := complete_inv built
      rw [e];exact size_cap f
    have := price limited (Or.inl rfl) path;omega

end RCompress.Brotli.Limit
