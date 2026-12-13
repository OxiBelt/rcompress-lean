import RCompress.Algorithms.OnlineSchedule
import RCompress.Cost.FrozenOptimum

namespace RCompress.Brotli.Encode.Optimal

def regions : Engine := ⟨online,fun a b => online_ok a b⟩

def pipeline {w : Nat} (engine : Engine) (base : Pipeline w) : Pipeline w where
  solve ps := do
    let x ← base.solve ps
    usingEngine engine x.mode x.books ps
  valid width ps fit := by
    obtain ⟨x,hit,ok⟩ := base.valid width ps fit
    obtain ⟨out,yes,solid,_⟩ := optimized_by engine width fit ok
    exact ⟨_,by simp [hit,yes],solid⟩

theorem agree {w n : Nat} {ps : List Phrase} {x : Candidate}
    (engine other : Engine) (width : legal w) (fit : ∀ q ∈ ps, Feasible w q) (base : x.Suitable ps) :
    (usingEngine engine x.mode x.books ps).map (Candidate.price w n) =
      (usingEngine other x.mode x.books ps).map (Candidate.price w n) := by
  obtain ⟨a,one,good,aMode,aKey,_,left⟩ := optimized_by engine width fit base
  obtain ⟨b,two,ok,bMode,bKey,_,right⟩ := optimized_by other width fit base
  rw [one,two,Option.map_some,Option.map_some]
  exact congrArg some (Nat.le_antisymm (bits_le (left b ok bMode bKey) _ _).1
    (bits_le (right a good aMode aKey) _ _).1)

end RCompress.Brotli.Encode.Optimal
