import RCompress.Formats.Zstd.Reverse.CommandFloor
import RCompress.Algorithms.Waves.TransferWitness

namespace RCompress.Zstd.Backward.Floor
open LZ RCompress.Zstd.Quotient

def flip (r : Repeats) : Repeats := ⟨r.second,r.first,r.third⟩

def swap (r : Repeats) : Nat → Repeats
  | 0 => r
  | n+1 => swap (flip r) n

def data (n : Nat) := List.replicate (5+4*n) (0 : UInt8) ++ [1]

theorem stream (rule : WindowRule) (n : Nat) {i : Nat} {r : Repeats} (space : 4 ≤ i)
    (a : 1 ≤ r.first ∧ r.first ≤ 4) (b : 1 ≤ r.second ∧ r.second ≤ 4) :
    Executes (Group.ctx rule) r (List.replicate i 0) [1] (List.replicate n loop)
      (List.replicate (4*n) 0 ++ [1]) (swap r n) := by
  induction n generalizing i r with
  | zero => exact .last ..
  | succ n ih =>
    have ready := ih (i := i+4) (r := flip r) (by omega) b a
    have move : Transition r 0 1 (flip r) := .inr (.inr (.inl ⟨.inr ⟨rfl,rfl⟩,rfl⟩))
    have ok : Copy ((Group.ctx rule).dictionary ++ List.replicate i 0 ++ [])
        (flip r).first (List.replicate 4 0) := by
      rw [List.append_nil]
      exact Wave.Direct.Shape.zeros b.1 (Nat.le_trans b.2 space) 4
    rw [List.replicate_succ,swap,show 4*(n+1) = 4+4*n by omega,← List.replicate_append_replicate,
      List.append_assoc]
    refine Executes.next (lits := []) (q := loop) (by unfold sized;decide) rfl move
      (Group.allowed _ ?_ ?_) rfl ok ?_
    · rw [List.length_replicate]
      exact Nat.le_trans b.2 space
    · exact Nat.le_trans b.2 (by decide)
    · rw [← List.replicate_append_replicate] at ready
      rw [List.append_nil];exact ready

theorem actual (rule : WindowRule) (n : Nat) :
    Executes (Group.ctx rule) initial [] [0,1] (witness n) (data n) (swap initial n) := by
  have more := stream rule n (i := 5) (r := initial) (by decide) (by decide) (by decide)
  have one : Transition initial 1 1 initial := .inr (.inl ⟨by decide,rfl,rfl⟩)
  have ok : Copy ((Group.ctx rule).dictionary ++ [] ++ [0]) initial.first (List.replicate 4 0) :=
    Wave.Direct.Shape.zeros (cap := 1) (by decide) (by decide) 4
  rw [data,← List.replicate_append_replicate,List.append_assoc]
  exact Executes.next (lits := [0]) (pool := [1]) (q := ⟨1,1,4⟩)
    (by unfold sized;decide) rfl one (Group.allowed _ (by decide) (by decide)) rfl ok more

def leastBytes (k : Nat) := if k = 0 then 1 else amount k + 2 + (17+13*(k-1))/8

theorem lower {qs : List Sequence} {rule : WindowRule} {r t : Repeats} {h a v : Bytes}
    (ok : Executes (Group.ctx rule) r h a qs v t) (small : v.length ≤ 131072) :
    leastBytes qs.length ≤ (Group.pack qs).length := by
  have wire := (Group.section_ok false none ok small).2.2.2.2
  have le := run ok
  rw [← size_eq (qs := qs) wire,sectionSize,count_eq,leastBytes]
  split <;> omega

theorem attains {n : Nat} (limit : n ≤ 32766) :
    (Group.pack (witness n)).length = leastBytes (n+1) := by
  have small : (data n).length ≤ 131072 := by
    rw [data,List.length_append,List.length_replicate];simp only [List.length_cons,List.length_nil];omega
  have wire := (Group.section_ok false none (actual .rfc n) small).2.2.2.2
  rw [← size_eq (qs := witness n) wire,tight,sectionSize,leastBytes]
  simp only [Nat.succ_ne_zero,ite_false];omega

end RCompress.Zstd.Backward.Floor
