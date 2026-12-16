import RCompress.Algorithms.Waves.ProbePermute

namespace RCompress.LZ.Wave.Joint.Probe.Normal
variable {α : Type} [BEq α] [LawfulBEq α]

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

theorem sameLength {β γ : Type} {xs : List β} {f : β → List γ} {n : Nat}
    (ok : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨one,each⟩ := List.forall_mem_cons.mp ok
    rw [List.flatMap_cons,List.length_append,one,ih each,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem volume {xs : List α} {n : Nat} (len : xs.length = n) :
    (enumerate n xs).length = factorial n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [enumerate,factorial,← len]
    refine sameLength ?_
    intro i mem
    rw [List.length_map]
    have fit : (xs.erase i).length = n := by rw [List.length_erase_of_mem mem,len];omega
    exact ih fit

theorem unique (xs : List α) (n : Nat) (ok : xs.Nodup) :
    (enumerate n xs).Nodup := by
  induction n generalizing xs with
  | zero => simp [enumerate]
  | succ n ih =>
    rw [enumerate]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun ne eq => ne (List.cons.inj eq).2) (ih _ (ok.erase i))
    · apply List.Pairwise.imp _ ok
      intro i j diff u mu v mv eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mv
      exact diff (List.cons.inj eq).1

theorem count (n : Nat) : (orders n).length = factorial n ∧ (orders n).Nodup := by
  refine ⟨volume (by simp [edges]),unique _ n ?_⟩
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne eq => ne (Option.some.inj eq)) (List.nodup_finRange _)

end RCompress.LZ.Wave.Joint.Probe.Normal
