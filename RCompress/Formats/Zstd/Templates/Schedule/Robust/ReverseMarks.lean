import RCompress.Formats.Zstd.Templates.Schedule.ShiftedMarks
import RCompress.Formats.Zstd.Templates.Schedule.LogOrdering

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def reflect (n : Nat) (m : Mark) : Mark := ⟨n-1-m.remaining,m.origin⟩
def mirror (n : Nat) (ms : List Mark) := ms.reverse.map (reflect n)

variable {s : State} {ms : List Mark} {n : Nat} {js : List Job}

theorem reflectTwice {n : Nat} {m : Mark} (lt : m.remaining < n) :
    reflect n (reflect n m) = m := by
  obtain ⟨i,a⟩ := m
  simp only [reflect] at lt ⊢
  congr 1
  omega

theorem involution (path : Route s js ms n) :
    mirror js.length (mirror js.length ms) = ms := by
  rw [mirror,mirror,← List.map_reverse,List.reverse_reverse,List.map_map]
  conv => rhs; rw [← List.map_id ms]
  exact List.map_congr_left (fun m hit => reflectTwice (before path m hit))

theorem grow (path : Route s js ms n) :
    mirror (js.length+1) ms = translate 1 (mirror js.length ms) := by
  rw [mirror,translate,mirror,List.map_map]
  apply List.map_congr_left
  rintro ⟨i,a⟩ h
  have bound := before path _ (List.mem_reverse.mp h)
  simp only [Function.comp_apply,reflect] at bound ⊢
  congr 1
  omega

theorem growCons (path : Route s js ms n) (a : Origin) :
    mirror (js.length+1) (⟨js.length,a⟩::ms) =
      translate 1 (mirror js.length ms) ++ [⟨0,a⟩] := by
  rw [← grow path,mirror,mirror,List.reverse_cons,List.map_append]
  simp [reflect]

end Robust

end RCompress.Zstd.Templates.Schedule
