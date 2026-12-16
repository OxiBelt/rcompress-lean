import RCompress.Algorithms.Waves.TransferWitness
import RCompress.Formats.Deflate.Learned.LearnedRunPosition

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint Wave.Direct

def body (k n : Nat) :=
  List.replicate k (Token.copy 1 10) ++ List.replicate n (Token.lit 0)

def plan (fresh : Bool) (k : Nat) :=
  List.replicate (lead fresh) (Token.lit 0) ++ body k (70-10*k)

theorem suffix (k n h : Nat) (pos : 0 < h) :
    Expands limits (zeros h) (body k n) (zeros (10*k+n)) := by
  induction k generalizing h with
  | zero =>
    simpa [zeros,body] using literals limits (zeros h) (zeros n)
  | succ k ih =>
    have next := ih (h+10) (by omega)
    unfold zeros at next ⊢
    rw [← List.replicate_append_replicate] at next
    rw [show 10*(k+1)+n = 10+(10*k+n) by omega,← List.replicate_append_replicate]
    rw [body,List.replicate_succ,List.cons_append]
    exact .cons ⟨by decide,List.length_replicate,Shape.zeros (by decide) pos 10⟩ next

theorem source (fresh : Bool) {k : Nat} (le : k ≤ 7) :
    Expands limits (query fresh).history (plan fresh k) (query fresh).source := by
  have seq := suffix k (70-10*k) 1 (by decide)
  rw [show 10*k+(70-10*k) = 70 by omega] at seq
  cases fresh
  · exact seq
  · exact Expands.cons (first := [0]) (rest := zeros 70) rfl seq

theorem permitted_plan (fresh : Bool) (k : Nat) : Allowed (plan fresh k) := by
  intro t seen
  simp only [plan,body,List.mem_append,List.mem_replicate] at seen
  rcases seen with h|h|h
  · exact .inl h.2
  · exact .inr h.2
  · exact .inl h.2

theorem active (fresh : Bool) {k : Nat} (le : k ≤ 7) :
    (book fresh).Supported (plan fresh k) := by
  apply ((book fresh).supported_iff (source fresh le)).mp
  intro t mem
  rcases permitted_plan fresh k t mem with rfl|rfl <;> cases fresh <;> decide +kernel

theorem numbers (fresh : Bool) :
    (List.range 8).all fun k =>
      decide (count (plan fresh k) = k ∧ Rebase.required (plan fresh k) ≤ 1 ∧
        Period.cost (size fresh) 1 (plan fresh k) = work fresh k) := by
  cases fresh <;> decide +kernel

theorem supported (fresh : Bool) {k : Nat} (le : k ≤ 7) :
    Physical (book fresh) (query fresh) ((book fresh).raw (plan fresh k))
      (plan fresh k) (232-k) (work fresh k) := by
  have src := source fresh le
  have spell := Learned.emit src (active fresh le)
  obtain ⟨ct,req,steps⟩ := of_decide_eq_true
    (List.all_eq_true.mp (numbers fresh) k (List.mem_range.mpr (by omega)))
  rw [← (layout fresh).2.1] at req steps
  have prog := Rebase.maximal src req
  obtain ⟨sched,len,_⟩ := Direct.optimal (Direct.live (prog.read src) (layout fresh).2.2.2)
  have run : Physical (book fresh) (query fresh) ((book fresh).raw (plan fresh k))
      (plan fresh k) ((book fresh).bitCount (plan fresh k)) (work fresh k) :=
    ⟨spell,_,prog,_,sched,len.trans ((Period.result src (layout fresh).2.2.2 _).symm.trans steps)⟩
  have charge := (cost run).2.2
  rwa [show 232-k = (book fresh).bitCount (plan fresh k) by omega]

end RCompress.Deflate.Learned.Run
