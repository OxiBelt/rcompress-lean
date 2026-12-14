import RCompress.Algorithms.SharedFold
import RCompress.Algorithms.DeflateBands

namespace RCompress.Deflate.Cache
open LZ

def fastStep (s : Tail) (t : Token) : Tail :=
  match t with
  | .lit b =>
    ⟨add s.ll b.toNat,s.dd,s.extra,s.fixed+symbolWidth b.toNat⟩
  | .copy d n =>
    if 1 ≤ d ∧ d ≤ 32768 ∧ 3 ≤ n ∧ n ≤ 258 then
      let a := Arithmetic.length n
      let b := Arithmetic.distance d
      let index := 257+a.symbol
      let bits := a.width+b.width
      ⟨add s.ll index,add s.dd b.symbol,s.extra+bits,s.fixed+symbolWidth index+5+bits⟩
    else step s t

theorem fast_eq : fastStep = step := by
  funext s t
  cases t with
  | lit b => rfl
  | copy d n =>
    rw [fastStep]
    split
    next ok =>
      obtain ⟨p,q,l,u⟩ := ok
      simp only [step,Training.symbol,Training.offset,Training.extra,fixedPrice,
        Arithmetic.length_eq l u,Arithmetic.distance_eq p q,Arithmetic.Cell,lengthSymbol]
      congr 1;omega
    next => rfl

def stats (tail : List Token) := done (tail.foldl fastStep begin)

theorem stats_eq (tail : List Token) : stats tail = capture tail := by
  rw [stats,fast_eq];exact cached_eq _

theorem room (ts : List Token) :
    (stats ts).ll.counts.size = 286 ∧ (stats ts).dd.counts.size = 30 := by
  simp [stats_eq,capture,scan]

end RCompress.Deflate.Cache
