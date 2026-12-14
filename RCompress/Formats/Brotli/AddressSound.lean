import RCompress.Formats.Brotli.AddressAudit

namespace RCompress.Brotli.Resize
open Wire

variable {e : Environment} {c : Coding} {s : Categories} {h : History}
  {k v : Nat} {bs : Bits} {result : Observed}

theorem observed {s : Categories} {h : History} {k v : Nat} {bs : Bits} (got : audit e c s h k bs v = some result) :
    ∃ a ss, Traced e c s h k result.output a ss ∧
      bs = a ++ result.rest ∧ result.peak = max v (bound ss) := by
  rw [audit] at got
  split at got
  next zero =>
    subst k
    split at got
    next yes => cases got; exact ⟨_,_,.endBlock yes,rfl,by simp [bound]⟩
    next => contradiction
  next pos =>
    split at got
    next => contradiction
    next op r parsed =>
      split at got
      next valid =>
        simp only [handoff] at got
        split at got
        next => contradiction
        next later issued =>
          by_cases good : progress h.bytes.size later.bytes.size s op.categories bs r = true
          · simp only [good,↓reduceIte] at got
            have moving := progress_iff.mp good
            have shorter := Grammar.consumed parsed
            have step : Prod.Lex (· < ·) (· < ·)
                (k-(later.bytes.size-h.bytes.size)+r.length,op.categories.rank)
                (k+bs.length,s.rank) := by
              by_cases length : k-(later.bytes.size-h.bytes.size)+r.length < k+bs.length
              · exact Prod.Lex.left _ _ length
              · rw [show k-(later.bytes.size-h.bytes.size)+r.length = k+bs.length by omega]
                exact Prod.Lex.right _ (by omega)
            obtain ⟨use,room⟩ := (issue_iff (insertion_gate parsed).1).mp issued
            obtain ⟨b,trace,sub,tail,amount⟩ := observed got
            obtain ⟨a,first,front⟩ := (Grammar.run_iff ..).mp parsed
            refine ⟨_,_,.command (by omega) first valid use room sub,?_,?_⟩
            · rw [front,tail,List.append_assoc]
            · rw [append,account,amount,Nat.max_assoc]
          · simp [good] at got
      next => contradiction
termination_by (k + bs.length,s.rank)
decreasing_by assumption

theorem congruent {w : Nat} (got : audit e c s h k bs v = some result)
    (adjust : min e.window result.peak = min w result.peak) :
    run (resize e w) c s h k bs = some (result.output,result.rest) := by
  obtain ⟨a,ss,tr,cons,amount⟩ := observed got
  have stable : Stable e.sources.lz.size e.window w ss := by
    rw [characterize]
    rw [amount] at adjust
    omega
  exact run_iff.mpr ⟨_,(tr.transfer stable).erase,cons⟩

theorem unchanged_max (got : audit e c s h k bs v = some result) :
    v ≤ result.peak ∧ result.peak ≤ max v result.output.bytes.size := by
  obtain ⟨_,_,tr,_,amount⟩ := observed got
  have := tr.bounded
  omega

end RCompress.Brotli.Resize
