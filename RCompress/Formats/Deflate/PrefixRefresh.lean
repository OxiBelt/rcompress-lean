import RCompress.Algorithms.Credit.SuffixCut
import RCompress.Formats.Deflate.LiveRead
import RCompress.Formats.Deflate.TrainedFrames

namespace RCompress.Deflate.Refresh
open LZ Credit

def limit := 33025

/-- Read back the shortest replaceable leading run only. -/
def stage (h : Bytes) (ts : List Token) :=
  let i := stop limits ts
  (Live.expand Tape.splitEngine 32768 h limit (ts.take i)).map fun xs => (xs,ts.drop i)

def replace (parser : Training.Source) (part : Bytes × List Token) :=
  parser.tokens [] part.1 ++ part.2

def change (parser : Training.Source) (h : Bytes) (ts : List Token) :=
  (stage h ts).map (replace parser)

variable {h x : Bytes} {ts : List Token}

theorem enough (valid : Expands limits h ts x) : amount (stop limits ts) ts ≤ limit := by
  have h := cut_size valid
  change amount _ _ < 32768+258 at h
  unfold limit;omega

theorem portion (valid : Expands limits h ts x) :
    stage h ts = some (x.take (amount (stop limits ts) ts),ts.drop (stop limits ts)) := by
  have ok := (prefix_valid valid (stop limits ts)).1
  have le := enough valid
  have hit : Live.expand Tape.splitEngine 32768 h limit (ts.take (stop limits ts)) =
      some (x.take (amount (stop limits ts) ts)) :=
    Live.expand_iff.mpr ⟨ok,by rw [List.length_take];omega⟩
  simp [stage,hit]

theorem revised (valid : Expands limits h ts x) (parser : Training.Source) :
    ∃ ys, change parser h ts = some ys ∧ Expands limits [] ys x := by
  rw [change,portion valid,Option.map_some]
  exact ⟨_,rfl,splice valid (Nat.le_refl _) (parser.valid ..)⟩

def shortest (slots depth : Nat) (xs : Bytes) :=
  Shortest.tokens (Shortest.fast [] xs slots depth)

theorem optimal {head : Bytes} {tokens ys : List Token}
    {slots depth : Nat} (ok : Expands limits [] ys head) (all : 32768 ≤ depth) :
    fixedBits (shortest slots depth head ++ tokens) ≤ fixedBits (ys ++ tokens) := by
  have free : (Shortest.graph [] head slots depth).Route 0 ys :=
    (Graph.complete_iff (by decide : 3 ≤ limits.minLength) all).mpr
      ((parse_initial ..).mpr ok)
  have le := Shortest.best_bits (Shortest.fast [] head slots depth) free
  rw [Shortest.total,Shortest.total] at le
  rw [Shortest.total,Shortest.total,shortest]
  simp only [Bellman.sum,List.map_append,List.sum_append] at le ⊢
  omega

end RCompress.Deflate.Refresh
