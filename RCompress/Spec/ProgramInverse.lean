import RCompress.Cost.RunOptimal

namespace RCompress.Brotli.Run
open Wire

variable {c : Code} {r : Repetition} {e : Extension} {n k space : Nat}
  {xs tail : Bits} {ws : List Nat}

theorem operation (ok : (readExtension c r).run xs = some (e,tail)) :
    ∃ a : Op, a.Valid ∧ c.Active a.symbol ∧ e = a.effect r ∧ xs = a.wire c ++ tail := by
  rw [readExtension,Grammar.run_bind] at ok
  obtain ⟨⟨sym,data⟩,read,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨live,rfl⟩ := Code.exact.mp read
  dsimp only at more
  split at more
  · contradiction
  next small =>
    rw [Grammar.run_bind,Grammar.run_field] at more
    obtain ⟨⟨a,suffix⟩,value,done⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨bound,rfl⟩ := readLow_iff.mp value
    cases done
    exact ⟨⟨sym,a⟩,⟨show sym ≤ 17 by omega,bound⟩,live,rfl,(List.append_assoc ..).symm⟩

theorem inverse (got : (lengths c r space k).run xs = some (ws,tail)) :
    ws.length ≤ k ∧ ∃ ops last, Expands r ops ws last ∧ Supported c ops ∧
      xs = encode c ops ++ tail := by
  induction k generalizing r space xs ws with
  | zero =>
    rw [lengths] at got
    split at got
    · cases got;exact ⟨Nat.le_refl _,[],_,.nil _,by simp [Supported],rfl⟩
    · contradiction
  | succ k ih =>
    rw [lengths] at got
    split at got
    · cases got;exact ⟨Nat.zero_le _,[],_,.nil _,by simp [Supported],rfl⟩
    rw [Grammar.run_bind] at got
    obtain ⟨⟨u,data⟩,head,more⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨a,valid,on,rfl,rfl⟩ := operation head
    dsimp only at more
    split at more
    next fit =>
      rw [Grammar.run_bind] at more
      obtain ⟨⟨widths,rest⟩,read,step⟩ := Option.bind_eq_some_iff.mp more
      dsimp only at step
      split at step
      next len =>
        cases step
        obtain ⟨_,ops,t,program,active,eq⟩ := ih read
        exact ⟨by rw [List.length_append,List.length_replicate];exact len,
          _,t,.cons valid fit.1 program,List.forall_mem_cons.mpr ⟨on,active⟩,
          by rw [eq];exact (List.append_assoc ..).symm⟩
      next => contradiction
    next => contradiction

theorem require {α : Type} {x : α} {v : Option α}
    (ok : (Grammar.requireSome v).run xs = some (x,tail)) : v = some x ∧ xs = tail := by
  cases v with
  | none => contradiction
  | some value => cases ok;exact ⟨rfl,rfl⟩

end RCompress.Brotli.Run
