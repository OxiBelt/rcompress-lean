import RCompress.Formats.Brotli.RunDigits

namespace RCompress.Brotli
open Wire PrefixCode

def Code.Limited (c : Code) (n : Nat) := ∀ s, c.Active s → s < n

variable {limit : Nat} {c : Code} {bits tail : Bits}

theorem complete_bound {depth : Nat} {ws : List Nat} (ok : complete depth ws = some c) :
    c.Limited ws.length := by
  rw [complete] at ok
  split at ok
  · split at ok
    · cases ok; exact fun _ active => width_pos active
    · contradiction
  · contradiction

theorem simple_bound {ids : List Nat} {skew : Bool} (ok : simpleBook limit ids skew = some c) :
    c.Limited limit := by
  rw [simpleBook.eq_def] at ok
  split at ok
  next valid =>
    split at ok
    next x =>
      cases ok
      intro s active
      change x = s at active
      subst s
      simpa using valid.2
    next =>
      simpa [assignSimple] using complete_bound ok
  next => contradiction

theorem require_iff {α : Type} {x : Option α} {v : α} :
    (Grammar.requireSome x).run bits = some (v,tail) ↔ x = some v ∧ bits = tail := by
  cases x <;> simp [Grammar.requireSome]

theorem simple_limited (ok : (simple limit).run bits = some (c,tail)) : c.Limited limit := by
  rw [simple,Grammar.run_bind] at ok
  obtain ⟨⟨_,_⟩,_,body⟩ := Option.bind_eq_some_iff.mp ok
  simp only [Grammar.run_bind] at body
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp body
  split at rest <;> rw [Grammar.run_bind] at rest <;>
    obtain ⟨⟨_,_⟩,_,seed⟩ := Option.bind_eq_some_iff.mp rest <;>
    exact simple_bound (require_iff.mp seed).1

theorem charge_run (w n : Nat) :
    ((List.replicate n w).map (cost 15)).sum = n*cost 15 w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.map_cons,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem widths_valid {tree : Code} {r : Repetition} {space : Nat} {ws : List Nat}
    (ok : (lengths tree r space limit).run bits = some (ws,tail)) :
    ws.length ≤ limit ∧ (ws.map (cost 15)).sum = space ∧ ∀ w ∈ ws, w ≤ 15 := by
  induction limit generalizing space r bits ws with
  | zero =>
    rw [lengths] at ok
    split at ok
    next empty => subst space;cases ok; simp
    next => contradiction
  | succ cap ih =>
    rw [lengths] at ok
    split at ok
    next empty => subst space;cases ok;simp
    next =>
      simp only [Grammar.run_bind] at ok
      obtain ⟨⟨e,tail'⟩,_,next⟩ := Option.bind_eq_some_iff.mp ok
      dsimp only at next
      split at next
      next gate =>
        simp only [Grammar.run_bind] at next
        obtain ⟨⟨suffix,r'⟩,run,done⟩ := Option.bind_eq_some_iff.mp next
        dsimp only at done
        split at done
        next size =>
          rw [Grammar.run_pure] at done
          cases done
          obtain ⟨bound,used,valid⟩ := ih run
          rw [List.length_append,List.length_replicate,List.map_append,List.sum_append,
            charge_run,used]
          refine ⟨size, Nat.add_sub_of_le gate.2.2.2,?_⟩
          intro v hv
          rcases List.mem_append.mp hv with same | after
          · rw [(List.mem_replicate.mp same).2]
            exact gate.1
          · exact valid _ after
        next => contradiction
      next => contradiction

theorem prefix_limited (ok : (prefixCode limit).run bits = some (c,tail)) : c.Limited limit := by
  rw [prefixCode,Grammar.run_bind] at ok
  obtain ⟨⟨mode,bs⟩,_,run⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at run
  split at run
  · exact simple_limited run
  · simp only [complex,Grammar.run_bind] at run
    obtain ⟨⟨_,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨ws,_⟩,shape,last⟩ := Option.bind_eq_some_iff.mp next
    have size := (widths_valid shape).1
    have bound := complete_bound (require_iff.mp last).1
    exact fun _ active => Nat.lt_of_lt_of_le (bound _ active) size

end RCompress.Brotli
