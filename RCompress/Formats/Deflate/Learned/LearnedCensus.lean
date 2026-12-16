import RCompress.Formats.Deflate.Learned.LearnedSweep
import RCompress.Algorithms.Waves.ProbeDispatch

namespace RCompress.Deflate.Learned.Census
open LZ Wave Wave.Joint

def sample (available : Bool) (ts : List Token) (rate : Token → Nat) (cap : Nat) :
    Probe.Input ts.length
  | none => available
  | some i => Joint.fits cap (ts.get i) && decide (0 < rate (ts.get i))

def observe (ts : List Token) (rate : Token → Nat) (cap i n : Nat) (fetch : Lookup Unit Unit) :=
  sample (!(fetch (i+n)).isEmpty) ts rate cap

def issue (ts : List Token) (rate : Token → Nat) (w cap i n : Nat)
    (fetch : Lookup Unit Unit) (t : Probe.Tree ts.length) :=
  let flags := t.run (observe ts rate cap i n fetch)
  ((List.finRange ts.length).filter flags).flatMap
    fun j => Quote.offer rate w cap i fetch (ts.get j)

theorem indices (ts : List Token) :
    (List.finRange ts.length).map ts.get = ts := by
  apply List.ext_getElem <;> simp

variable {ts : List Token} {t : Probe.Tree ts.length} {n : Nat}

theorem activity (rate : Token → Nat) (w cap i : Nat) (fetch : Lookup Unit Unit)
    (ok : t.Exact) (same : ∀ u ∈ ts, u.size = n) (j : Fin ts.length) :
    t.run (observe ts rate cap i n fetch) j =
      !(Quote.offer rate w cap i fetch (ts.get j)).isEmpty := by
  rw [ok,Probe.output,observe,sample,sample,Quote.offer]
  have eq := same _ (ts.get_mem j)
  rw [eq]
  cases fit : Joint.fits cap (ts.get j) <;> by_cases on : 0 < rate (ts.get j) <;>
    simp [on,-List.get_eq_getElem]

theorem select {α β : Type} (ls : List α) {test : α → Bool} {f : α → List β}
    (ok : ∀ a, test a = !(f a).isEmpty) :
    (ls.filter test).flatMap f = ls.flatMap f := by
  induction ls with
  | nil => rfl
  | cons j js ih =>
    rw [List.filter_cons,ok,List.flatMap_cons]
    cases h : f j <;> simp [ih,h]

theorem ordered (rate : Token → Nat) (w cap i : Nat) (fetch : Lookup Unit Unit)
    (ok : t.Exact) (same : ∀ u ∈ ts, u.size = n) :
    issue ts rate w cap i n fetch t = ts.flatMap (Quote.offer rate w cap i fetch) := by
  rw [issue,select _ (activity rate w cap i fetch ok same)]
  calc
    _ = ((List.finRange ts.length).map ts.get).flatMap (Quote.offer rate w cap i fetch) :=
      (List.flatMap_map ..).symm
    _ = _ := by rw [indices]

end RCompress.Deflate.Learned.Census
