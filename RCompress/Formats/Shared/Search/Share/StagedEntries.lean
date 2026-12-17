import RCompress.Formats.Shared.Search.Share.ThreePlans

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

open Length

abbrev Reader := Nat → Bytes → Option Nat

/-- Capture a caller-supplied directory only on the projected path.
    The compiled closure takes a previously computed target length. -/
def stage (b : Bank) (n : Nat) (j : Job) (path : Path) (dir : WordTable) : Reader :=
  if j.shape.family.extent n = 0 then
    let answer := collapsed b.size j.rows
    let fixed := j.shape.lead ++ j.shape.trail
    fun _ out => if out = fixed then answer else none
  else
    let expected := j.shape.extent n
    let run := Path.compile b j dir path
    let lead := j.shape.lead
    let trail := j.shape.trail
    fun m out => if m = expected then (peel lead trail out).bind run else none

theorem refineStage (b : Bank) (n : Nat) (j : Job) (path : Path)
    (dir : WordTable)
    (valid : j.shape.family.extent n ≠ 0 → path = .project → dir = b.compile j.shape.family)
    (rule : Policy) :
    stage b n j path dir = (preparePage b n j rule).ask := by
  funext m out
  rw [stage,preparePage]
  split
  · rfl
  next nonempty =>
    rw [kernel b j dir path (valid nonempty) (rule b.size j)]
    rfl

def batch (b : Bank) (n : Nat) (choose : Selection) (js : List Job) (f : Family) :=
  let here := members js f
  let dir := shared b n f choose here
  here.map fun j => stage b n j (choose j) dir

theorem batch_eq (b : Bank) (n : Nat) (choose : Selection) (js : List Job) (f : Family)
    (rule : Policy) :
    batch b n choose js f =
      (members js f).map (fun j => (preparePage b n j rule).ask) := by
  unfold batch
  apply List.map_congr_left
  intro j mem
  exact refineStage b n j _ _ (available b n f choose mem) rule

end RCompress.Shared.Search.Share
