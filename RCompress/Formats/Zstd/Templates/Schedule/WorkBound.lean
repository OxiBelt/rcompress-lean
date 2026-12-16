import RCompress.Formats.Zstd.Templates.Schedule.ActiveRows

namespace RCompress.Zstd.Templates.Schedule
open Huffman

def work (js : List Job) := (js.map (fun j => (active j).length)).sum

def touches : List Job → Nat
  | [] => 0
  | j::js => (changes (loop js).view j (loop js).count).length + touches js

theorem writes (js : List Job) : touches js = work js := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [touches,changes,List.length_map,ih];rfl

theorem work_bound {w : Nat} {js : List Job} (width : ∀ j ∈ js, (active j).length ≤ w) :
    touches js ≤ js.length*w := by
  rw [writes]
  induction js with
  | nil => simp [work]
  | cons j js ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp width
    have h := ih tail
    simp only [work,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at h ⊢
    omega

theorem stored {js : List Job} (s : State) :
    ((loop js).view.best s).marks.length ≤ js.length ∧
    ((loop js).view.best s).saved ≤ baseline js ∧
    ((loop js).view.best s).saved-(loop js).base.saved < 16 := by
  have eq := (correct js).2.2
  have h : Exact (loop js).view js := eq.symm ▸ exactSolve js
  obtain ⟨n,run,cap⟩ := h.sound s
  have le := range h s
  have := fourBits s
  change _ ≤ _ ∧ _ ≤ _ ∧ _ - (loop js).view.common.saved < 16
  exact ⟨length run,by omega,by omega⟩

end RCompress.Zstd.Templates.Schedule
