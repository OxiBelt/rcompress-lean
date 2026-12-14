import RCompress.Formats.Brotli.Header

namespace RCompress.Brotli.Resize
open Wire

theorem original {w : Window} {bs tail : Bits} {shared : Bool}
    (got : (window shared).run bs = some (w,tail)) : bs = w.wire ++ tail := by
  simp only [window,Grammar.run_bind] at got
  obtain ⟨⟨bit,r⟩,fst,more⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨a,head,eq⟩ := (Grammar.run_iff ..).mp fst
  change a = [bit] at head
  subst a
  subst bs
  cases bit with
  | false => cases more; rfl
  | true =>
    simp only [↓reduceIte,Grammar.run_bind,Grammar.run_field] at more
    obtain ⟨⟨primary,_⟩,first,rest⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,rfl⟩ := readLow_iff.mp first
    dsimp only at rest
    split at rest
    next high =>
      cases rest
      simp [Window.wire,show primary+17 ≠ 16 by omega,high,
        show ¬primary+17 < 16 by omega]
    next low =>
      have h : primary = 0 := by omega
      subst primary
      simp only [Grammar.run_bind,Grammar.run_field] at rest
      obtain ⟨⟨secondary,_⟩,second,last⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨bound,rfl⟩ := readLow_iff.mp second
      dsimp only at last
      split at last
      next zero => subst secondary; cases last; rfl
      next nonzero =>
        split at last
        next small =>
          cases last
          have le : secondary+8 < 16 := by omega
          simp [Window.wire,le,show secondary+8 ≠ 16 by omega,show secondary+8 ≠ 17 by omega]
          rfl
        next ext =>
          have eq : secondary = 1 := by omega
          subst secondary
          split at last
          next =>
            simp only [Grammar.run_bind,Grammar.run_field] at last
            obtain ⟨⟨b,r⟩,reserve,extRead⟩ := Option.bind_eq_some_iff.mp last
            obtain ⟨bits,flag,rfl⟩ := (Grammar.run_iff ..).mp reserve
            change bits = [b] at flag
            subst bits
            obtain ⟨⟨n,_⟩,read,done⟩ := Option.bind_eq_some_iff.mp extRead
            obtain ⟨_,rfl⟩ := readLow_iff.mp read
            dsimp only at done
            split at done
            next good =>
              cases done
              rw [good.1]
              rfl
            next => contradiction
          next => contradiction

end RCompress.Brotli.Resize
