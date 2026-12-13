import RCompress.Formats.Brotli.TrainBook

namespace RCompress.Brotli.Write.Train
open Wire PrefixCode Run

variable {a : Alphabet} {code c : Code} {ops : List Op} {ws : List Nat} {r : Repetition}
  {s n d : Nat} {xs rest : Bits}

theorem bits_per_command (on : Supported (.regular a) ops) :
    ops.length ≤ (Run.encode (.regular a) ops).length := by
  induction ops with
  | nil => exact Nat.le_refl _
  | cons op ops ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp on
    have large : 0 < (Code.word (.regular a) op.symbol).length := a.progress head
    have := ih tail
    change (op::ops).length ≤ (op.wire (.regular a) ++ Run.encode (.regular a) ops).length
    rw [List.length_cons,List.length_append,Op.wire,List.length_append];omega

theorem body_floor (on : Supported (.regular a) ops) (ok : Expands {} ops ws r)
    (completeInput : mass 15 ws = 32768) :
    2 ≤ (Run.encode (.regular a) ops).length := by
  have small := bits_per_command on
  cases ok with
  | nil => contradiction
  | @cons _ _ op ops ws valid bound more =>
    by_cases short : ops.length = 0
    · have eq := List.length_eq_zero_iff.mp short
      subst ops
      cases more
      have probable : op.symbol ≥ 16 := by
        by_cases dir : op.symbol < 16
        · simp [mass,Op.effect,extend,dir] at completeInput
          have pos : op.symbol ≠ 0 := by intro zero;simp [Brotli.cost,zero] at completeInput
          have less := Nat.pow_le_pow_right (by decide : 0 < 2) (show 15-op.symbol ≤ 14 by omega)
          rw [Brotli.cost,ite_eq_right pos] at completeInput;omega
        · omega
      have fit := valid.1
      have extra : 2 ≤ extraBits op.symbol := by unfold extraBits;split <;> first | omega | split <;> omega
      rw [Run.encode,List.flatMap_singleton,Op.wire,List.length_append,low_length];omega
    · rw [List.length_cons] at small;omega

def Regular (n : Nat) (c : Code) :=
  ∃ ds, ds.length ≤ n ∧ Fits ds 15 ∧ used ds 15 = 32768 ∧ Aux.Canonical c ds

def Facts (n : Nat) (c : Code) (bs : Bits) :=
  min (4+alphabetBits n) 12 ≤ bs.length ∧ ((∃ v, c = .single v) ∨ Regular n c)

theorem filled (size : ws.length ≤ n) (hi : d ≤ 15) (h : complete d ws = some c) : Regular n c := by
  obtain ⟨fit,full,rfl⟩ := complete_inv h
  have exact := height fit.2 full hi
  exact ⟨ws,size,⟨Nat.le_of_eq exact,fun i m => Nat.le_trans (fit.2 i m) hi⟩,exact,
    fun _ => ⟨Iff.rfl,rfl⟩⟩

theorem simple_form {ids : List Nat} {skew : Bool} (h : simpleBook n ids skew = some c) :
    (∃ v, c = .single v) ∨ Regular n c := by
  unfold simpleBook at h
  split at h
  · split at h
    · cases h;exact .inl ⟨_,rfl⟩
    · exact .inr (filled (by simp [assignSimple]) (by decide) h)
  · contradiction

theorem simple_floor (read : (simple n).run xs = some (c,[])) :
    Facts n c (low 2 1 ++ xs) := by
  rw [simple,Grammar.run_bind,Grammar.run_field] at read
  obtain ⟨⟨k,data⟩,head,next⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,rfl⟩ := readLow_iff.mp head
  dsimp only at next
  rw [Grammar.run_bind] at next
  obtain ⟨⟨ids,tail⟩,values,finish⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨len,_,rfl⟩ := readFields_iff.mp values
  constructor
  · rw [List.length_append,List.length_append,low_length,low_length,List.length_append,
      putFields_len,len,Nat.succ_mul];omega
  · dsimp only at finish
    split at finish <;> rw [Grammar.run_bind] at finish <;>
      obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp finish <;>
      exact simple_form (require_iff.mp done).1

theorem complex_floor (skip : s ≤ 3) (read : (complex n s).run xs = some (c,[])) :
    Facts n c (low 2 s ++ xs) := by
  rw [complex,Grammar.run_bind] at read
  obtain ⟨⟨aux,data⟩,first,more⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨es,len,limit,built,rfl⟩ := length_inverse first
  dsimp only at more
  rw [Grammar.run_bind] at more
  obtain ⟨⟨ds,tail⟩,got,done⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨made,rfl⟩ := require done
  refine ⟨?_,.inr (filled (widths_valid got).1 (Nat.le_refl _) made)⟩
  rw [List.length_append,low_length,List.length_append]
  obtain ⟨_,ops,t,run,on,rfl⟩ := inverse got
  cases aux with
  | single i =>
    have := (Aux.single_inv built).1
    have := fields_cost es;omega
  | regular a =>
    have full := (Aux.regular_info (by omega : s+es.length ≤ 18)
      (fun i h => Nat.lt_succ_of_le (limit i h)) built).1
    have price := (FlatCost.charge es).2
    have body := body_floor on run (Aux.lengths_stop got).1
    rw [List.append_nil]
    omega

theorem facts (read : (prefixCode n).accepts c xs) : Facts n c xs := by
  have got := (prefixCode n).run_append read []
  rw [List.append_nil,prefixCode,Grammar.run_bind,Grammar.run_field] at got
  obtain ⟨⟨s,data⟩,head,next⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨le,rfl⟩ := readLow_iff.mp head
  dsimp only at next
  split at next
  next one => subst s;exact simple_floor next
  next => exact complex_floor (by omega) next

end RCompress.Brotli.Write.Train
