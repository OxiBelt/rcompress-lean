import RCompress.Formats.Zstd.Templates.Schedule.FixedMinimum

namespace RCompress.Zstd.Templates.Schedule
open Huffman

variable {s : State} {js : List Job} {ms : List Mark} {n m : Nat}

theorem before (run : Route s js ms n) : ∀ x ∈ ms, x.remaining < js.length := by
  induction run with
  | nil => simp
  | keep _ ih =>
    intro a mem
    have := ih a mem
    rw [List.length_cons]
    omega
  | use _ _ ih =>
    rw [List.forall_mem_cons]
    simp only [List.length_cons]
    exact ⟨Nat.lt_succ_self _,fun a mem => Nat.lt_succ_of_lt (ih a mem)⟩

theorem ordered (run : Route s js ms n) :
    ms.Pairwise (fun a b => b.remaining < a.remaining) := by
  induction run with
  | nil => exact .nil
  | keep _ ih => exact ih
  | use _ tail ih => exact List.pairwise_cons.mpr ⟨before tail,ih⟩

theorem unique (run : Route s js ms n) (second : Route s js ms m) : n = m := by
  induction run generalizing m with
  | nil => cases second;rfl
  | keep tail ih =>
    cases second with
    | keep prior => exact congrArg (_+·) (ih prior)
    | use _ _ => exact (Nat.lt_irrefl _ (before tail _ List.mem_cons_self)).elim
  | use _ _ ih =>
    cases second with
    | keep prior => exact (Nat.lt_irrefl _ (before prior _ List.mem_cons_self)).elim
    | use _ prior => exact congrArg (_+·) (ih prior)

end RCompress.Zstd.Templates.Schedule
