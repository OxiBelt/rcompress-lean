import RCompress.Formats.Zstd.Templates.Schedule.BlockGrammar
import RCompress.Formats.Zstd.Templates.Schedule.LogOrdering
import RCompress.Formats.Zstd.Templates.Schedule.ActiveRows
import RCompress.Formats.Zstd.Templates.Schedule.FixedMinimum

namespace RCompress.Zstd.Templates.Schedule
open Huffman

variable {s : State} {ms : List Mark} {n : Nat} {chunks : List Bytes}

theorem miss (run : Route s (jobs chunks) ms n) :
    pull chunks.length ms = (none,ms) := by
  cases ms with
  | nil => rfl
  | cons m rest =>
    have h := before run m List.mem_cons_self
    rw [jobs,List.length_map] at h
    simp [pull,Nat.ne_of_lt h]

theorem realizes (run : Route s (jobs chunks) ms n) (ok : Fits chunks)
    (rule : WindowRule) (hist : Bytes) :
    ∃ t, Decoded (Group.ctx rule) (tracks s) hist (render s ms chunks.length chunks)
      chunks.flatten t ∧ (Group.body (render s ms chunks.length chunks)).length = n := by
  induction chunks generalizing s ms n hist with
  | nil =>
    cases run
    exact ⟨_,.nil ..,rfl⟩
  | cons x xs ih =>
    have cap := ok x List.mem_cons_self
    have fits : Fits xs := fun y e => ok y (List.mem_cons_of_mem _ e)
    change Route s (job x :: jobs xs) ms n at run
    rw [List.length_cons,render,Nat.add_sub_cancel,List.flatten_cons]
    cases run with
    | keep tail =>
      rw [miss tail]
      obtain ⟨t,sem,total⟩ := ih tail fits (hist++x)
      refine ⟨t,.cons (.raw (select_plain ..) cap) sem,?_⟩
      rw [Group.body,List.flatMap_cons,List.length_append]
      exact congr (congrArg Nat.add (plainCost x xs.isEmpty)) total
    | @use _ _ _ rest _ a hit tail =>
      have eq : (jobs xs).length = xs.length := List.length_map _
      rw [eq,pull,ite_eq_left rfl]
      obtain ⟨t,sem,total⟩ := ih tail fits (hist++x)
      refine ⟨t,.cons (part cap s (some a) (by simpa using hit) _ rule hist) sem,?_⟩
      rw [Group.body,List.flatMap_cons,List.length_append]
      exact congr (congrArg Nat.add (codedCost s a x xs.isEmpty)) total

end RCompress.Zstd.Templates.Schedule
