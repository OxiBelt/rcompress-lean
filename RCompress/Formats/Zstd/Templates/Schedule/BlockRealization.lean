import RCompress.Formats.Zstd.Templates.Schedule.FeasibleBlocks
import RCompress.Formats.Zstd.Templates.LiteralBlock

namespace RCompress.Zstd.Templates.Schedule
open Huffman

def tracks (s : State) : Tracks := {tree := s.map Pairs.book}
def plan (s : State) (a : Origin) : Plan := ⟨a,decide (s ≠ some a)⟩
def emit (s : State) (xs : Bytes) (last : Bool) : State → Block
  | none => selectBlock last xs
  | some a => (plan s a).block last xs

def after (s pick : State) : State := pick.orElse (fun _ => s)

theorem permitted {a : Origin} {xs : Bytes} (ok : a ∈ (job xs).allowed) (s : State) :
    (plan s a).valid (tracks s).tree xs := by
  refine ⟨inRange.mp ok,?_⟩
  intro reuse
  have eq : s = some a := by simpa [plan] using reuse
  rw [eq];rfl

theorem part {xs : Bytes} (lim : xs.length ≤ 131072) (s pick : State)
    (allowed : ∀ a, pick = some a → a ∈ (job xs).allowed) (last : Bool)
    (rule : WindowRule) (hist : Bytes) :
    Part (Group.ctx rule) (tracks s) hist (emit s xs last pick) xs (tracks (after s pick)) := by
  cases pick with
  | none => exact .raw (select_plain ..) lim
  | some a =>
    exact Plan.transfer (p := plan s a) (s := tracks s) (permitted (allowed _ rfl) s)
      lim last rule hist

theorem legal {xs : Bytes} (lim : xs.length ≤ 131072) (s pick : State)
    (last : Bool) :
    Block.Valid 131072 (emit s xs last pick) ∧ (emit s xs last pick).last = last := by
  cases pick with
  | none => exact ⟨select_valid _ lim,select_last ..⟩
  | some a => exact ⟨(plan s a).validBlock last lim,rfl⟩

end RCompress.Zstd.Templates.Schedule
