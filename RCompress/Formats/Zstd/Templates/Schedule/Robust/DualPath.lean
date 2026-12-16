import RCompress.Formats.Zstd.Templates.Schedule.Robust.ReverseMarks
import RCompress.Formats.Zstd.Templates.Schedule.Robust.TransferPrice

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

variable {s t : State} {ms : List Mark} {js : List Job} {n : Nat}

theorem exitJoin (s : State) (ms ns : List Mark) :
    exitState s (translate 1 ms ++ ns) = exitState (exitState s ms) ns := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    rw [translate,List.map_cons,List.cons_append,exitState,exitState]
    exact ih _

theorem lastPlain (path : Route s js ms n) (j : Job) :
    Route s (js++[j]) (translate 1 ms) (n+j.plain) ∧
    exitState s (translate 1 ms) = exitState s ms := by
  have h := link path (Route.keep (j := j) (.nil _))
  rw [List.append_nil,Nat.add_zero] at h
  have e := exitJoin s ms []
  rw [List.append_nil] at e
  exact ⟨h,e⟩

theorem lastTable (path : Route s js ms n) {j : Job} {a : Origin} (ok : a ∈ j.allowed) :
    Route s (js++[j]) (translate 1 ms ++ [⟨0,a⟩])
      (n+(j.reuse+due (exitState s ms) (some a))) ∧
    exitState s (translate 1 ms ++ [⟨0,a⟩]) = some a := by
  have h := link path (Route.use ok (.nil _))
  rw [Nat.add_zero] at h
  exact ⟨h,exitJoin ..⟩

theorem reversePrice (path : Route s js ms n) (t : State) :
    ∃ m, Route t js.reverse (mirror js.length ms) m ∧
      n + due (exitState s ms) t + credit s =
      m + due (exitState t (mirror js.length ms)) s + credit t := by
  induction path with
  | nil s => exact ⟨0,.nil _,by simpa [exitState,mirror] using dual s t⟩
  | @keep s j js ms n tail ih =>
    obtain ⟨m,p,eq⟩ := ih
    obtain ⟨ok,e⟩ := lastPlain p j
    rw [List.reverse_cons,List.length_cons,grow tail,e]
    exact ⟨_,ok,by omega⟩
  | @use s j js ms n a hit tail ih =>
    obtain ⟨m,p,eq⟩ := ih
    obtain ⟨ok,e⟩ := lastTable p hit
    rw [List.reverse_cons,List.length_cons,growCons tail,e,exitState]
    dsimp only
    have cross := dual s (some a)
    change charge s a + _ = _ at cross
    exact ⟨_,ok,by omega⟩

end Robust

end RCompress.Zstd.Templates.Schedule
