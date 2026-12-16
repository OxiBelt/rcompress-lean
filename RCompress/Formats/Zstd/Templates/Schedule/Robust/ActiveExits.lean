import RCompress.Formats.Zstd.Templates.Schedule.Robust.VirtualProbe

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def pool (s : State) (js : List Job) := s :: (js.flatMap active).map some

theorem untouched {a : Origin} {js : List Job} (absent : a ∉ js.flatMap active) :
    (solve js).slot a = {} := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons,List.mem_append,not_or] at absent
    simp only [solve,update,ite_eq_right absent.1]
    exact ih absent.2

theorem zeroOutside {s t : State} {js : List Job} (absent : t ∉ pool s js) :
    benefit s js t = 0 := by
  cases t with
  | none => exact noBenefit _ _
  | some a =>
    have no : a ∉ (backward s js).flatMap active := by
      intro present
      apply absent
      rw [backward,List.flatMap_append,List.mem_append] at present
      rw [pool,List.mem_cons]
      rcases present with rev|one
      · obtain ⟨j,hit,key⟩ := List.mem_flatMap.mp rev
        exact .inr (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨j,List.mem_reverse.mp hit,key⟩))
      · rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,(seedEffect s).2.1] at one
        cases s <;> simp_all
    rw [← readout,forward,(correct _).2.2,relative,Profile.best,untouched no,prefer]
    simp

theorem entries (s : State) (js : List Job) :
    (pool s js).length = 1+work js := by
  simp [pool,work,List.length_flatMap,Nat.add_comm]

theorem sparse (s : State) (chunks : List Bytes) :
    (pool s (jobs chunks)).length ≤ 1+16*chunks.length := by
  rw [entries,← writes,Nat.mul_comm 16]
  exact Nat.add_le_add_left (workload chunks) _

end Robust

end RCompress.Zstd.Templates.Schedule
