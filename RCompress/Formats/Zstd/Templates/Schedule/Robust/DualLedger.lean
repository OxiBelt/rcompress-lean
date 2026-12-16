import RCompress.Formats.Zstd.Templates.Schedule.Robust.MinimaxPath

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

/-- The terminal-preference ledger is built in normal source order.
    No input reversal or per-exit call to the solver is required. -/
def scan (s : State) (js : List Job) :=
  js.foldl advance (advance {} (gate s))

theorem forward (s : State) (js : List Job) : scan s js = loop (backward s js) := by
  simp [scan,loop,backward]

def relative (f : Profile) (t : State) := (f.best t).saved-f.common.saved

theorem saturated (s : State) (js : List Job) :
    value s js+((loop js).view.best s).saved = baseline js := by
  rw [value,(correct js).2.2]
  exact (optimal (exactSolve js) s).2

theorem readout (s : State) (js : List Job) :
    relative (scan s js).view = benefit s js := by
  rw [forward]
  funext t
  unfold relative benefit
  have upper := saturated none (backward s js)
  rw [Profile.best] at upper
  have lower := saturated t (backward s js)
  omega

theorem rows (s : State) (js : List Job) :
    (scan s js).rows.size = 241 ∧ (scan s js).count = js.length+1 := by
  rw [forward]
  have h := correct (backward s js)
  exact ⟨h.1,by rw [h.2.1];simp [backward]⟩

end Robust

end RCompress.Zstd.Templates.Schedule
