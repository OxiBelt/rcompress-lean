import RCompress.Spec.TinyOrders

namespace RCompress.Brotli.Run.Tiny
open PrefixCode Wire Aux

def attempt (n : Nat) (ws ids : List Nat) (skew : Bool) : Option Bits := do
  if 2 ≤ ids.length ∧ ids.length ≤ 4 ∧ (ids.length ≠ 4 → skew = false) ∧
      assignSimple n ids skew = paddedTo n ws then
    let _ ← simpleBook n ids skew
    return low 2 1 ++ simpleBits n ids skew
  else none

def simpleWires (n : Nat) (ws : List Nat) :=
  let ss := support ws
  if ss.length ≤ 4 then
    (orders ss.length ss).flatMap fun ids => [false,true].filterMap (attempt n ws ids)
  else []

variable {ws ids : List Nat} {n : Nat} {xs tail : Bits} {skew : Bool} {c : Code}

theorem work (n : Nat) (ws : List Nat) : (simpleWires n ws).length ≤ 48 := by
  have two (lists : List (List Nat)) :
      (lists.flatMap fun ids => [false,true].filterMap (attempt n ws ids)).length ≤
        lists.length * 2 := by
    induction lists with
    | nil => simp
    | cons ids more ih =>
      have h : ([false,true].filterMap (attempt n ws ids)).length ≤ 2 := List.length_filterMap_le ..
      rw [List.flatMap_cons,List.length_cons,List.length_append];omega
  unfold simpleWires
  dsimp only;split
  next small =>
    apply Nat.le_trans (two _)
    rw [number rfl]
    have bound : ∀ i : Fin 5, fact i.val * 2 ≤ 48 := by decide +kernel
    exact bound ⟨_,Nat.lt_succ_of_le small⟩
  next => simp

theorem built (n : Nat) (ws : List Nat) (h : attempt n ws ids skew = some xs) :
    ∃ c, (prefixCode n).accepts c xs ∧ Canonical c ws := by
  rw [attempt] at h
  split at h
  next good =>
    obtain ⟨lo,hi,sel,shape⟩ := good
    obtain ⟨c,book,done⟩ := Option.bind_eq_some_iff.mp h
    cases done
    refine ⟨c,?_,?_⟩
    · have valid := book
      unfold simpleBook at valid
      split at valid
      next both =>
        have range i m := of_decide_eq_true (List.all_eq_true.mp both.2 i m)
        have yes := read_simple ⟨by omega,hi⟩ sel range book []
        rw [List.append_nil] at yes
        exact accept_of_run yes
      next => contradiction
    · unfold simpleBook at book
      split at book
      · split at book
        · simp at lo
        next =>
          rw [shape] at book
          obtain ⟨_,_,rfl⟩ := complete_inv book
          exact (Canonical.pad (n := n)).mp (fun _ => ⟨Iff.rfl,rfl⟩)
      · contradiction
  next => contradiction

theorem sound (hit : xs ∈ simpleWires n ws) :
    ∃ c, (prefixCode n).accepts c xs ∧ Canonical c ws := by
  unfold simpleWires at hit
  dsimp only at hit
  split at hit
  · obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp hit
    obtain ⟨_,_,yes⟩ := List.mem_filterMap.mp mem
    exact built n ws yes
  · contradiction

theorem all_simple (ok : Input n ws) (same : Has c ws)
    (count : 1 ≤ ids.length ∧ ids.length ≤ 4) (select : ids.length ≠ 4 → skew = false)
    (book : simpleBook n ids skew = some c) :
    low 2 1 ++ simpleBits n ids skew ∈ simpleWires n ws := by
  obtain ⟨reorder,lo,eq⟩ := info ok same count book
  have bound : (support ws).length ≤ 4 := reorder.length_eq ▸ count.2
  unfold simpleWires
  dsimp only
  rw [ite_eq_left bound]
  exact List.mem_flatMap.mpr ⟨ids,enumerate reorder,List.mem_filterMap.mpr
    ⟨skew,by cases skew <;> simp,by simp [attempt,lo,count.2,eq,book];exact select⟩⟩

theorem accepts_all (ok : Input n ws) (same : Has c ws)
    (read : (simple n).run tail = some (c,[])) : low 2 1 ++ tail ∈ simpleWires n ws := by
  rw [simple,Grammar.run_bind,Grammar.run_field] at read
  obtain ⟨⟨k,more⟩,head,next⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨le,rfl⟩ := readLow_iff.mp head
  dsimp only at next
  rw [Grammar.run_bind] at next
  obtain ⟨⟨ids,rest⟩,values,finish⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨len,_,rfl⟩ := readFields_iff.mp values
  have count : 1 ≤ ids.length ∧ ids.length ≤ 4 := by omega
  dsimp only at finish
  split at finish
  next large =>
    cases rest with
    | nil => contradiction
    | cons bit rest =>
      rw [Grammar.run_bind,Grammar.run_bit,Option.bind_some] at finish
      obtain ⟨yes,rfl⟩ := require finish
      have h := all_simple ok same count (by intro;omega) yes
      simpa [simpleBits,len,large] using h
  next short =>
    rw [Grammar.run_bind,Grammar.run_pure,Option.bind_some] at finish
    obtain ⟨yes,rfl⟩ := require finish
    have h := all_simple ok same count (fun _ => rfl) yes
    simpa [simpleBits,len,show ¬ k+1 = 4 by omega] using h

end RCompress.Brotli.Run.Tiny
