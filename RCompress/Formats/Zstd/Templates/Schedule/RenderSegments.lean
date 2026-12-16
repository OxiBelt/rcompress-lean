import RCompress.Formats.Zstd.Templates.Schedule.BoundaryPrice
import RCompress.Formats.Zstd.Templates.Schedule.RenderPath

namespace RCompress.Zstd.Templates.Schedule
open Huffman

/-- Requires only the current batch and an indication that no later block remains. -/
def segment (finalBatch : Bool) (s : State) (ms : List Mark) (count : Nat) :
    List Bytes → List Block
  | [] => []
  | x::xs =>
    let step := pull (count-1) ms
    emit s x (finalBatch && xs.isEmpty) step.1 ::
      segment finalBatch (after s step.1) step.2 (count-1) xs

variable {s t : State} {ms ns : List Mark} {n k : Nat} {xs ys : List Bytes}

theorem carryPull (right : Route t (jobs ys) ns k) (count : Nat) (ms : List Mark) :
    pull (count+ys.length) (translate ys.length ms ++ ns) =
      ((pull count ms).1,translate ys.length (pull count ms).2 ++ ns) := by
  cases ms with
  | nil =>
    change pull (count+ys.length) ns = (none,ns)
    cases ns with
    | nil => rfl
    | cons m ns =>
      have h := before right m List.mem_cons_self
      rw [jobs,List.length_map] at h
      rw [pull,ite_eq_right (by omega)]
  | cons m ms =>
    obtain ⟨i,a⟩ := m
    by_cases eq : i = count <;> simp [pull,translate,eq]

theorem carryExit (s : State) (count : Nat) (ms : List Mark) :
    exitState (after s (pull count ms).1) (pull count ms).2 = exitState s ms := by
  cases ms with
  | nil => rfl
  | cons m ms =>
    rw [pull]
    split <;> rfl

theorem tailRun {x : Bytes} (left : Route s (jobs (x::xs)) ms n) :
    ∃ m, Route (after s (pull xs.length ms).1) (jobs xs) (pull xs.length ms).2 m := by
  change Route s (job x :: jobs xs) ms n at left
  cases left with
  | keep tail => rw [miss tail];exact ⟨_,tail⟩
  | use _ tail =>
    rw [show (jobs xs).length = xs.length by simp [jobs],pull,ite_eq_left rfl]
    exact ⟨_,tail⟩

theorem stitch (left : Route s (jobs xs) ms n)
    (right : Route t (jobs ys) ns k) :
    render s (translate ys.length ms ++ ns) (xs++ys).length (xs++ys) =
    segment ys.isEmpty s ms xs.length xs ++ render (exitState s ms) ns ys.length ys := by
  induction xs generalizing s ms n with
  | nil => cases left;rfl
  | cons x xs ih =>
    rw [List.cons_append,render,segment,List.length_cons,List.length_cons,
      Nat.add_sub_cancel,Nat.add_sub_cancel,List.length_append,carryPull right]
    have flags : (xs++ys).isEmpty = (ys.isEmpty && xs.isEmpty) := by
      cases xs <;> cases ys <;> rfl
    rw [flags,List.cons_append]
    simp only
    obtain ⟨_,tail⟩ := tailRun left
    rw [← List.length_append,ih tail,carryExit]

end RCompress.Zstd.Templates.Schedule
