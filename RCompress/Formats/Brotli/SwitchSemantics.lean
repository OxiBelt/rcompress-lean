import RCompress.Formats.Brotli.Switch

namespace RCompress.Brotli.SwitchRule
open Wire

/-- RFC 7932 §§2 and 6. A type code names the type before the
    current one, the cyclic successor, or an explicit new type. -/
def Names (s : Category) (tag k : Nat) :=
  (tag = 0 ∧ k = s.previous) ∨
  (tag = 1 ∧ k = (s.current+1)%s.size) ∨ tag = k+2

inductive Step (s : Category) : Category → Bits → Prop where
  | only : s.codes = none → Step s s []
  | continueBlock {sw} : s.codes = some sw → 0 < s.remaining →
      Step s {s with remaining := s.remaining-1} []
  | switchBlock {sw tag rank n a b c k} :
      s.codes = some sw → s.remaining = 0 →
      sw.types.symbol.accepts tag a → sw.counts.symbol.accepts rank b →
      Band.Extra blockCounts rank n c → Names s tag k →
      k < s.size → k ≠ s.current → Step s (s.change k n) (a ++ (b ++ c))

variable {s t : Category} {bs rest : Bits} {tag k : Nat}

theorem names : Names s tag k ↔ k = nextType s tag := by
  unfold Names nextType
  split
  · omega
  split <;> omega

theorem grammar : s.request.accepts t bs ↔ Step s t bs := by
  constructor
  · rw [Category.request]
    split
    next single =>
      rintro ⟨rfl,rfl⟩
      exact .only single
    next sw multi =>
      split
      next more =>
        rintro ⟨rfl,rfl⟩
        exact .continueBlock multi (Nat.pos_of_ne_zero more)
      next empty =>
        rintro ⟨code,a,_,first,⟨n,_,_,⟨rank,b,c,cnt,extra,rfl⟩,done,rfl⟩,rfl⟩
        dsimp only at done
        split at done
        next valid =>
          obtain ⟨rfl,rfl⟩ := done
          rw [List.append_nil]
          exact .switchBlock multi (Classical.byContradiction empty) first cnt extra
            (names.mpr rfl) valid.1 valid.2.2
        next => contradiction
  · intro yes
    rw [Category.request]
    cases yes with
    | only single => rw [single];exact ⟨rfl,rfl⟩
    | continueBlock multi more =>
      simp only [multi,ne_eq,Nat.ne_of_gt more,not_false_eq_true,↓reduceIte]
      exact ⟨rfl,rfl⟩
    | @switchBlock sw code rank n a b c k multi empty first count extra word fit diff =>
      have pos : 0 < n := (Band.extra_iff blocks_ok |>.mp extra).1
      have name := names.mp word
      subst k
      simp only [multi,empty,ne_eq,not_true_eq_false,↓reduceIte]
      refine ⟨code,a,_,first,⟨n,b++c,[],⟨rank,b,c,count,extra,rfl⟩,?_,by simp⟩,rfl⟩
      dsimp only
      simp only [fit,pos,diff,not_false_eq_true,and_self,↓reduceIte]
      exact ⟨rfl,rfl⟩

theorem exact : s.request.run bs = some (t,rest) ↔
    ∃ a, Step s t a ∧ bs = a++rest := by
  simp only [Grammar.run_iff,grammar]

theorem adjacent (read : s.request.run bs = some (t,rest))
    (multiple : s.codes ≠ none) (due : s.remaining = 0) : t.current ≠ s.current := by
  obtain ⟨_,step,_⟩ := exact.mp read
  cases step with
  | only no => contradiction
  | continueBlock _ pos => omega
  | switchBlock _ _ _ _ _ _ _ different => exact different

end RCompress.Brotli.SwitchRule
