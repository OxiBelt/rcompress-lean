import RCompress.Algorithms.TicketMemo
import RCompress.Algorithms.BurstLoop

namespace RCompress.Brotli.Encode.Optimal.Burst.Columns
open Cache

def stage (k : Nat) (m : Config) (p : Rates) (v : Live) (rev : List Item) (later : Row) :=
  if rev.isEmpty then later
  else if useRun k rev then foldWith shared m p v rev later
  else regular m p v (original v rev) later

def execute (k : Nat) (m : Config) (p : Rates) (r : Recent) (ps : List Phrase) :=
  let t := Burst.record [] (Cache.initial r) [] ps
  let step := fun later (z : Job) =>
    stage k m p z.source z.rev (fill m p (after z.source z.rev) z.crossing later)
  get (t.revJobs.foldl step (stage k m p t.last t.trailing emptyRow)) 7

theorem stage_eq : stage = solveRun := by
  funext k m p v rev later
  rw [stage,same,direct]
  rfl

theorem exact (k : Nat) : execute k = (Burst.engine k).eval := by
  funext m p r ps
  rw [execute,stage_eq,engine]
  simp only [stack]
  rfl

def accelerated (k : Nat) : Engine where
  eval := execute k
  optimal width valid m p r := by rw [exact];exact (engine k).optimal width valid m p r

end RCompress.Brotli.Encode.Optimal.Burst.Columns
