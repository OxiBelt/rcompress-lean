import RCompress.Formats.Deflate.Learned.LearnedFused

namespace RCompress.Deflate.Learned.Quote
open LZ Wave Wave.Joint

abbrev Store := Ring.Store Unit Unit

def push (r : Request) (rate : Token → Nat) (i : Nat) (q : Store) :=
  let a := r.work.restricted
  if i < a.input.size then
    (Row.order Unit Unit).prune ((a.edges i).flatMap
      (offer rate r.width r.work.cap i (fun j => q.read [] (j-i))))
  else [Row.empty (Flat.tariff rate 0)]

def loop (r : Request) (rate : Token → Nat) (slots : Nat) : Nat → Store
  | 0 => Local.Recent.init slots []
  | d+1 =>
    let old := loop r rate slots d
    old.push (push r rate (r.work.restricted.input.size-d) old)

def solver (r : Request) (rate : Token → Nat) (fixed : Nat) :=
  let i := r.history.length
  let a := r.work.restricted
  let slots := min (span a) r.source.length
  let q := loop r rate slots (a.input.size-i)
  Joint.finish (Flat.tariff rate fixed) (push r rate i q)

def fused (b : Model) (k : Layout) (r : Request) :=
  solver r (reader b k) b.fixed

variable (b : Model) (k : Layout) (r : Request)

theorem step (i : Nat) (q : Store) :
    push r (reader b k) i q =
      Ring.compute (guardTariff b r) r.work.restricted r.width r.work.cap i q := by
  simp only [push,Ring.compute,Joint.step,expand]
  split
  · congr 1
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro t hit
    exact one b k r _ (edge (r := r) hit)
  · rfl

theorem cache (slots d : Nat) :
    loop r (reader b k) slots d =
      Ring.run (guardTariff b r) r.work.restricted r.width r.work.cap slots d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [loop,Ring.run,ih,step]

theorem stable : fused b k r = early b r := by
  simp only [fused,solver,cache,step]
  rfl

theorem ordered (wide : 0 < r.width) : fused b k r = baseline b r :=
  (stable b k r).trans (unchanged b wide)

theorem valid (wide : 0 < r.width) :
    Final b r r.work.routes (fused b k r) := by
  rw [ordered b k r wide]
  exact ready b wide

end RCompress.Deflate.Learned.Quote
