import RCompress.Algorithms.Reservation.MarkComparison

namespace RCompress.LZ.Reservation

namespace Marks
open Plan

/-- Two payload objectives. Each logical get is charged once, even
    when it returns zero for an as-yet absent word. -/
structure Model where
  bytes : Nat
  gets : Nat
  deriving Repr, DecidableEq

def atMost (a b : Model) := a.bytes ≤ b.bytes ∧ a.gets ≤ b.gets

def survives (a b : Model) : Bool := decide
  (b.bytes > a.bytes ∨ b.gets > a.gets ∨ a = b)

theorem exactFront (a b : Model) :
    survives a b ↔ ∀ c, c ∈ [a,b] → atMost c a → c = a := by
  simp only [survives,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false,atMost]
  grind

def width (p : Budget) (v : Nat) :=
  let n := stride v*(priceLimit p v+1)
  if n ≤ 1 then 0 else (n-1).log2+1

def model (p : Budget) (v : Nat) (m : Packed) : Model × Model :=
  let (xs,post) := replay m
  let dense := Model.mk (((v+1)*width p v+7)/8) (m.probes+xs.length)
  let packed := Model.mk (m.bits.size*8) (m.reads+post+(v+1))
  (dense,packed)

theorem markPrice {p : Budget} {v : Nat} {m : Packed}
    (ok : buildPacked p v = .ok m) :
    (model p v m).2 = ⟨(m.high/64+1)*8,2*m.high+1⟩ := by
  obtain ⟨_,_,track,_⟩ := reference ok
  have ⟨pre,post,_⟩ := paid ok
  simp only [model,track.storage]
  congr 1
  omega

theorem densePrice {p : Budget} {v : Nat} {m : Packed}
    (ok : buildPacked p v = .ok m) :
    (model p v m).1.gets ≤ 3*v := by
  obtain ⟨s,_,track,len⟩ := reference ok
  obtain ⟨xs,best,_⟩ := successSpace ok
  have low := best.1.1.height
  have high := (paid ok).2.2.1
  simp only [model,replayEq track len best,List.length_reverse]
  omega

end Marks

end RCompress.LZ.Reservation
