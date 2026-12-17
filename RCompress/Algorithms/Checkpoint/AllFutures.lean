import RCompress.Algorithms.Checkpoint.ResidualCut

namespace RCompress.LZ.Checkpoint
open Credit

/-- Compare only future token languages and their emitted bytes.
    Neither the retained history nor a physical state is observed here. -/
def Futures (p : Limits) (h g : Bytes) :=
  ∀ ts, decode p h ts = decode p g ts

def probe (p : Limits) (h : Bytes) (i m : Nat) :=
  (decode p h [.copy (i+1) m]).bind (fun x => x[0]?)

variable {p : Limits} {h g : Bytes} {i m : Nat}

theorem seen (pos : 0 < m) (lo : p.minLength ≤ m) (hi : m ≤ p.maxLength)
    (inRange : i < p.window) (h : Bytes) : probe p h i m = h.reverse[i]? := by
  have range : Range p (i+1) m := ⟨inRange,pos,lo,hi⟩
  by_cases present : i < h.length
  · have fits : i+1 ≤ h.length := present
    cases m with
    | zero => omega
    | succ m =>
      simp [probe,decode,step?,range,fits,scalar,List.getElem?_reverse present,
        show h.length-(i+1) = h.length-1-i by omega,
        List.getElem?_eq_getElem (by omega : h.length-1-i < h.length)]
  · have far : ¬ i+1 ≤ h.length := present
    simp [probe,decode,step?,far,List.getElem?_eq_none (by simp;omega : h.reverse.length ≤ i)]

theorem transferAll (eq : retain p.window h = retain p.window g) : Futures p h g := by
  intro ts
  apply Option.ext
  intro x
  rw [decode_iff,decode_iff]
  have run (a : Bytes) : Expands p a ts x ↔
      feed p (start p a x.length) ts = .ok (x,start p (a++x) 0) := by
    rw [feed_iff];simp
  rw [run h,run g]
  have after : retain p.window (h++x) = retain p.window (g++x) := by
    rw [← retain_append p.window h x,eq,retain_append]
  rw [start,start,start,start,eq,after]

theorem futures (pos : 0 < m) (lo : p.minLength ≤ m) (hi : m ≤ p.maxLength) :
    Futures p h g ↔ retain p.window h = retain p.window g := by
  refine ⟨fun same => ?_,transferAll⟩
  have e (a : Bytes) : (retain p.window a).reverse = a.reverse.take p.window :=
    List.take_reverse.symm
  rw [← List.reverse_inj,e,e]
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take,List.getElem?_take]
  split
  next small =>
    rw [← seen pos lo hi small,← seen pos lo hi small,probe,probe,same]
  next => rfl

end RCompress.LZ.Checkpoint
