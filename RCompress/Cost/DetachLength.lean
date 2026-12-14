import RCompress.Cost.DetachCost

namespace RCompress.Deflate.Detach
open LZ

variable {g h x : Bytes} {t : Token} {ts : List Token} {dict : Array UInt8}

theorem tokenPrice (ok : Step limits (dict.toList++g) t x) (later : Bytes) :
    (edit dict ((g++x++later).take 2) g.length t).length = 1+(charge g.length t).extra := by
  cases t with
  | lit => rfl
  | copy d n =>
    by_cases fit : d ≤ g.length
    · simp [edit,fit,charge,zero]
    have len : x.length = n := ok.2.1
    have low : 3 ≤ n := ok.1.2.2.1
    have use := Nat.lt_of_not_ge fit
    have le : borrowed g.length d n ≤ n := Nat.min_le_left ..
    simp only [edit,charge,fit,↓reduceIte,List.length_append,List.length_map,loaded,
      head ok.2.2 len use,List.length_take,len,Nat.min_eq_left le]
    by_cases keep : 3 ≤ n-borrowed g.length d n
    · simp only [keep,↓reduceIte,List.length_singleton];omega
    · simp only [keep,↓reduceIte,List.length_map,List.length_take,List.length_append,len]
      omega

theorem price (ok : Expands limits (dict.toList++g) ts x) :
    (walk dict ((g++x).take 2) g.length ts []).length = ts.length+(meter g.length ts).extra := by
  induction ts generalizing g x with
  | nil => rfl
  | cons t ts ih =>
    by_cases late : 32768 ≤ g.length
    · rw [walk,ite_eq_left late,meter,ite_eq_left late];rfl
    obtain ⟨a,b,step,tail,rfl⟩ := expands_cons.mp ok
    rw [advance _ _ _ _ (by omega),List.length_append,← List.append_assoc,tokenPrice step,
      meter,ite_eq_right late,List.length_cons]
    rw [List.append_assoc] at tail
    rw [← step.size,← List.length_append,ih tail]
    dsimp only;omega

theorem measured (ok : Expands limits dict.toList ts x) :
    (detached dict ts).length = ts.length+(meter 0 ts).extra := by
  have e : Expands limits (dict.toList++[]) ts x := by simpa
  rw [detached,preview_eq ok]
  exact price e

theorem limited (ok : Expands limits dict.toList ts x) :
    (detached dict ts).length ≤ ts.length+32642 := by
  rw [measured ok]
  exact Nat.add_le_add_left (total ok).2.2 _

end RCompress.Deflate.Detach
