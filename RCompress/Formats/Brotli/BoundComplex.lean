import RCompress.Spec.BoundSimple

namespace RCompress.Brotli.Bounded
open Wire PrefixCode Run

variable {n cap s : Nat} {c : Code} {xs rest : Bits} {ws : List Nat}

theorem last_live (endRule : Closed ws) (built : complete 15 ws = some c) :
    c.Limited cap ↔ ws.length ≤ cap := by
  constructor
  · intro all
    by_cases enough : ws.length ≤ cap
    · exact enough
    have inside : ws.length-1 < ws.length := by omega
    rw [Closed,List.getLast?_eq_getElem?,List.getElem?_eq_getElem inside] at endRule
    have pos : 0 < width ws (ws.length-1) := by
      rw [width,List.getElem?_eq_getElem inside,Option.getD_some]
      exact Nat.pos_of_ne_zero (fun eq => endRule (congrArg some eq))
    obtain ⟨_,_,rfl⟩ := complete_inv built
    have := all _ pos;omega
  · intro enough i active
    exact Nat.lt_of_lt_of_le (complete_bound built _ active) enough

theorem resized {cl : Code} (read : (lengths cl {} 32768 n).run xs = some (ws,rest))
    (size : ws.length ≤ cap) :
    (lengths cl {} 32768 cap).run xs = some (ws,rest) := by
  obtain ⟨sum,last⟩ := Aux.lengths_stop read
  obtain ⟨_,_,_,program,on,rfl⟩ := inverse read
  rw [← sum]
  exact program.read on size last rest

theorem reduced (size : cap ≤ n) :
    (complex cap s).run xs = some (c,rest) ↔
    (complex n s).run xs = some (c,rest) ∧ c.Limited cap := by
  constructor
  · intro found
    rw [complex,Grammar.run_bind] at found
    obtain ⟨⟨code,data⟩,first,more⟩ := Option.bind_eq_some_iff.mp found
    dsimp only at more
    rw [Grammar.run_bind] at more
    obtain ⟨⟨ws,tail⟩,read,done⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at done
    obtain ⟨built,rfl⟩ := require_iff.mp done
    have len := (widths_valid read).1
    have wide := resized read (Nat.le_trans len size)
    refine ⟨?_,(last_live (Aux.lengths_stop read).2 built).mpr len⟩
    simp only [complex,Grammar.run_bind,first,Option.bind_some,wide,done]
  · rintro ⟨found,small⟩
    rw [complex,Grammar.run_bind] at found
    obtain ⟨⟨code,data⟩,first,more⟩ := Option.bind_eq_some_iff.mp found
    dsimp only at more
    rw [Grammar.run_bind] at more
    obtain ⟨⟨ws,tail⟩,read,done⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at done
    obtain ⟨built,rfl⟩ := require_iff.mp done
    have narrow := resized read ((last_live (Aux.lengths_stop read).2 built).mp small)
    simp only [complex,Grammar.run_bind,first,Option.bind_some,narrow,done]

def limited (n cap : Nat) : Grammar Code := do
  let mode ← Grammar.field 2
  if mode = 1 then selected n cap
  else do
    let c ← lengthCode mode
    Collapse.accelerated cap c

theorem limited_iff (size : cap ≤ n) :
    (limited n cap).run xs = some (c,rest) ↔
    (prefixCode n).run xs = some (c,rest) ∧ c.Limited cap := by
  rw [limited,prefixCode,Grammar.run_bind,Grammar.run_bind]
  cases (Grammar.field 2).run xs with
  | none => simp
  | some pair =>
    obtain ⟨k,tail⟩ := pair
    simp only [Option.bind_some]
    split
    · exact selected_iff
    · rw [Collapse.accelerated_eq]
      exact reduced size

end RCompress.Brotli.Bounded
