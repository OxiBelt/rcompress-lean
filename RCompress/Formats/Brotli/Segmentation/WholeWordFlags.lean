import RCompress.Formats.Brotli.Segmentation.PaddedQuartets

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

def prepare (k : Layout) (cs : List Bytes) := cs.map fun x => read k (code x)
def transfers (op : Rewrite) (ts : List Record) := ts.map fun r => r.transition op

def assemble (op : Rewrite) (ts : List Record) (qs : List Nat) :=
  (ts.zip qs).flatMap fun (r,q) => r.inner op q

theorem traceEq (m : Layout) (op : Rewrite) {cs : List Bytes}
    (complete : Complete cs) {q : Nat} (lo : q < Segment.width op) :
    assemble op (prepare m cs) (carry (Segment.width op) q (transfers op (prepare m cs))) =
      flags op q cs.flatten := by
  induction cs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨len,rest⟩ := List.forall_mem_cons.mp complete
    have next : ending op q x < Segment.width op := stays (valid op x) lo
    rw [List.flatten_cons,Lane.splitAt]
    simp only [prepare,transfers,List.map_cons,summarizes m len,carry,endState lo,assemble,
      List.zip_cons_cons,List.flatMap_cons,reports m len op lo]
    exact congrArg (flags op q x ++ ·) (ih rest next)

def scan (op : Rewrite) (q : Nat) (ts : List Record) :=
  assemble op ts (parallel (Segment.width op) q (transfers op ts))

theorem whole (m : Layout) (op : Rewrite) {cs : List Bytes}
    (ok : Complete cs) {q : Nat} (lo : q < Segment.width op) :
    scan op q (prepare m cs) = flags op q cs.flatten := by
  rw [scan,parallel_eq lo,traceEq m op ok lo]

def mask (m : Layout) (op : Rewrite) (q : Nat) (xs : Bytes) :=
  (scan op q (prepare m (chunks xs))).take xs.length

theorem maskEq (m : Layout) (op : Rewrite) (xs : Bytes) {q : Nat} (lo : q < Segment.width op) :
    mask m op q xs = flags op q xs := by
  rw [mask,whole m op (complete xs) lo,paddingSafe]

theorem maskSize (m : Layout) (op : Rewrite) (xs : Bytes) :
    (mask m op 0 xs).length = xs.length := by
  rw [maskEq m op xs (widthPos op),Lane.extent]

end Tile

end RCompress.Brotli.Segment
