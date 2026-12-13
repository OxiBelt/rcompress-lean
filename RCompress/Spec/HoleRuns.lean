import RCompress.Cost.TrainRegret
import RCompress.Spec.SingleShape

namespace RCompress.Brotli.Write.Hole
open PrefixCode Run Wire

def Uses (ops : List Op) (w : Nat) := ∃ op ∈ ops, op.symbol = w
def present (ws : List Nat) := (ws.filter (fun w => 0 < w)).length

variable {a : Alphabet} {ops : List Op} {ws : List Nat} {r t : Repetition} {w : Nat}

theorem used_word (on : Supported (.regular a) ops) (hit : Uses ops w) :
    0 < (a.word w).length ∧
    ops.length + (a.word w).length + extraBits w ≤ (Run.encode (.regular a) ops).length+1 := by
  induction ops with
  | nil => obtain ⟨_,m,_⟩ := hit;contradiction
  | cons op ops ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp on
    have progress : 0 < (a.word op.symbol).length := a.progress head
    have price : (Run.encode (.regular a) (op::ops)).length =
        (a.word op.symbol).length + extraBits op.symbol + (Run.encode (.regular a) ops).length := by
      rw [Run.encode,List.flatMap_cons,List.length_append,Op.wire,List.length_append,low_length];rfl
    rw [List.length_cons,price]
    obtain ⟨x,m,eq⟩ := hit
    rcases List.mem_cons.mp m with rfl|later
    · have := Train.bits_per_command tail
      subst w
      exact ⟨progress,by omega⟩
    · obtain ⟨positive,cost⟩ := ih tail ⟨_,later,eq⟩
      exact ⟨positive,by omega⟩

theorem more_than_one (ok : Expands {} ops ws t) (hit : Uses ops 16)
    (massive : mass 15 ws = 32768) : 2 ≤ ops.length := by
  cases ok with
  | nil => contradiction
  | @cons _ _ op ops ws valid _ tail =>
    by_cases empty : ops = []
    · subst ops
      cases tail
      obtain ⟨a,m,h⟩ := hit
      have same := List.mem_singleton.mp m
      subst a
      have bound := valid.2
      rw [h,show extraBits 16 = 2 by rfl] at bound
      simp [mass,Op.effect,extend,h,old,radix,Brotli.cost,List.sum_replicate_nat] at massive
      omega
    · have := List.length_pos_iff.mpr empty
      rw [List.length_cons];omega

theorem no_copy (ok : Expands r ops ws t) (none : ¬Uses ops 16) :
    present ws ≤ ops.length ∧ (¬Uses ops 17 → ws = ops.map Op.symbol) := by
  induction ok with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | @cons r t a ops ws valid _ _ ih =>
    have low : a.symbol ≠ 16 := fun eq => none ⟨a,List.mem_cons_self ..,eq⟩
    have rest (w : Nat) (avoid : ¬Uses (a::ops) w) : ¬Uses ops w := by
      rintro ⟨b,h,yes⟩
      exact avoid ⟨_,List.mem_cons_of_mem _ h,yes⟩
    obtain ⟨bound,all⟩ := ih (rest _ none)
    by_cases direct : a.symbol < 16
    · simp only [Op.effect,extend,direct,↓reduceIte,List.replicate_one,List.singleton_append,
        List.map_cons,List.length_cons,List.cons.injEq,true_and]
      constructor
      · rw [present,List.filter_cons];split
        · exact Nat.succ_le_succ bound
        · exact Nat.le_succ_of_le bound
      · intro noZero
        exact all (rest _ noZero)
    · have eq : a.symbol = 17 := by have := valid.1;omega
      constructor
      · simpa [present,Op.effect,extend,eq,List.filter_replicate] using Nat.le_succ_of_le bound
      · intro noZero
        exact False.elim (noZero ⟨a,List.mem_cons_self ..,eq⟩)

end RCompress.Brotli.Write.Hole
