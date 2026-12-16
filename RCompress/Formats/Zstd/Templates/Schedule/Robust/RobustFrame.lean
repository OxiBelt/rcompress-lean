import RCompress.Formats.Zstd.Templates.Schedule.Robust.RobustSolve
import RCompress.Formats.Zstd.Templates.Schedule.RenderSegments

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def continueWith (s : State) (xs : List Bytes) (ms : List Mark) (ys : List Bytes) :=
  let t := exitState s ms
  let suffix := decisionAt t (jobs ys)
  segment ys.isEmpty s ms xs.length xs ++ render t suffix ys.length ys

def predict (xs : List Bytes) := decideBatch none (jobs xs)
def respond (xs ys : List Bytes) := wrap (continueWith none xs (predict xs).marks ys)

variable {s : State} {ms : List Mark} {xs ys : List Bytes} {n : Nat}

theorem continuation (path : Route s (jobs xs) ms n) (ys : List Bytes) :
    ∃ marks, Route s (jobs (xs++ys)) marks (n+value (exitState s ms) (jobs ys)) ∧
      continueWith s xs ms ys = render s marks (xs++ys).length (xs++ys) := by
  have tail := (optimalAt (exitState s ms) (jobs ys)).1
  have ok := link path tail
  have join : jobs (xs++ys) = jobs xs ++ jobs ys := List.map_append
  rw [show (jobs ys).length = ys.length from List.length_map _,← join] at ok
  exact ⟨_,ok,(stitch path tail).symm⟩

theorem response (ok : Fits (xs++ys)) (ne : xs++ys ≠ []) (rule : WindowRule) :
    Stream (Group.profile rule) (respond xs ys) (xs++ys).flatten ∧
    (respond xs ys).length = 6+(predict xs).cost+
      value (exitState none (predict xs).marks) (jobs ys) := by
  have run : Route none (jobs xs) (predict xs).marks (predict xs).cost :=
    (minimax none (jobs xs)).1
  obtain ⟨m,path,eq⟩ := continuation run ys
  obtain ⟨_,sem,total⟩ := realizes path ok rule []
  rw [respond,eq]
  refine ⟨frame_valid (shape ne ok _ _ _) sem,?_⟩
  rw [wrap,List.length_append,total,show plainHeader.bytes.length = 6 by decide +kernel,Nat.add_assoc]

theorem compare (ok : Fits (xs++ys)) (ne : xs++ys ≠ []) :
    (respond xs ys).length ≤ (frame (xs++ys)).length+(predict xs).risk := by
  rw [(response ok ne .rfc).2,forecast ok]
  have limit : Within none (jobs xs) (predict xs).marks (predict xs).cost (predict xs).risk :=
    (minimax none (jobs xs)).2.1
  have h := limit (jobs ys)
  rw [← show jobs (xs++ys) = jobs xs ++ jobs ys from List.map_append] at h
  change _ ≤ 6+value none (jobs (xs++ys)) + _
  omega

end Robust

end RCompress.Zstd.Templates.Schedule
