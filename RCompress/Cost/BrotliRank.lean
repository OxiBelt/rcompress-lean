import RCompress.Formats.Brotli.Resume.Pump

namespace RCompress.Brotli.Resume
open Wire

def maxCount := 16793840

def counters (s : Categories) :=
  s.commands.remaining ≤ maxCount ∧ s.distances.remaining ≤ maxCount

def Bounded : Stage → Prop
  | .body _ _ _ _ s _ => counters s
  | _ => True

theorem count_upper {code : Code} {bits tail : Bits} {n : Nat}
    (ok : (blockCount code).run bits = some (n,tail)) : n ≤ maxCount := by
  obtain ⟨⟨tag,xs⟩,_,h⟩ := Option.bind_eq_some_iff.mp ok
  change Band.parse blockCounts tag xs = some (n,tail) at h
  have := (Band.parse_iff blocks_ok).mp h
  unfold maxCount
  omega

theorem initial_count {s : Category} {bits tail : Bits}
    (ok : category.run bits = some (s,tail)) : s.remaining ≤ maxCount := by
  rw [category,Grammar.run_bind] at ok
  obtain ⟨⟨_,_⟩,_,more⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at more
  split at more
  · cases more;exact Nat.zero_le _
  · simp only [Grammar.run_bind] at more
    obtain ⟨_,_,sub⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp sub
    obtain ⟨⟨_,_⟩,count,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact count_upper count

theorem loaded {s : Categories} {c : Coding} {large : Bool} {bits : Bits}
    (ok : (coding large).accepts (s,c) bits) : counters s := by
  have h := Grammar.run_append _ ok []
  simp only [coding,Grammar.run_bind] at h
  obtain ⟨⟨_,_⟩,_,e⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,cmd,t⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨_,_⟩,dist,rest⟩ := Option.bind_eq_some_iff.mp t
  iterate 10 obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  split at rest
  · cases rest;exact ⟨initial_count cmd,initial_count dist⟩
  · contradiction

theorem next_count {s t : Category} {bits tail : Bits}
    (le : s.remaining ≤ maxCount) (hit : s.request.run bits = some (t,tail)) :
    t.remaining ≤ maxCount := by
  unfold Category.request at hit
  split at hit
  · cases hit;exact le
  split at hit
  · cases hit;simp only;omega
  · simp only [Grammar.run_bind] at hit
    obtain ⟨⟨_,_⟩,_,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨_,_⟩,count,endEq⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at endEq
    split at endEq
    · cases endEq
      exact Nat.le_trans (Nat.sub_le ..) (count_upper count)
    · contradiction

theorem request_count {c : Coding} {s next : Category} {cmd : Command} {bits rest : Bits}
    (le : s.remaining ≤ maxCount) (ok : (command c s).run bits = some ((cmd,next),rest)) :
    next.remaining ≤ maxCount := by
  simp only [command,Grammar.run_bind] at ok
  obtain ⟨⟨_,_⟩,top,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,mid⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨⟨_,_⟩,_,tail⟩ := Option.bind_eq_some_iff.mp mid
  dsimp only at tail
  split at tail
  · rw [Grammar.run_bind] at tail
    obtain ⟨⟨_,_⟩,_,done⟩ := Option.bind_eq_some_iff.mp tail
    cases done
    exact next_count le top
  · contradiction

theorem distance_count {t c} {d : Category} {r q ins v s tail bits}
    (le : d.remaining ≤ maxCount)
    (ok : (reference t c d r q ins).run bits = some ((v,s),tail)) : s.remaining ≤ maxCount := by
  unfold reference at ok
  split at ok
  · simp only [Grammar.run_bind,Grammar.run_pure,Option.bind_some,Option.bind_eq_some_iff,
      Prod.exists,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,_,_,_,_,_,⟨_,rfl⟩,_⟩ := ok
    exact le
  · simp only [Grammar.run_bind,Grammar.run_pure,Option.bind_some,Option.bind_eq_some_iff,
      Prod.exists,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,_,top,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,rfl⟩,_⟩ := ok
    exact next_count le top

theorem plan_bound {e : Environment} {s : Categories} {c h k op bits} (le : counters s)
    (ok : (plan e c s h k).accepts op bits) : counters op.categories := by
  have first := Grammar.run_append _ ok []
  rw [plan,instruction,Grammar.run_bind] at first
  obtain ⟨⟨⟨_,_⟩,_⟩,cmd,more⟩ := Option.bind_eq_some_iff.mp first
  dsimp only at more
  split at more
  next => contradiction
  next =>
    rw [Grammar.run_bind] at more
    obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at rest
    split at rest
    · cases rest
      exact ⟨request_count le.1 cmd,le.2⟩
    · rw [Grammar.run_bind] at rest
      obtain ⟨⟨⟨_,_⟩,_⟩,ref,done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      exact ⟨request_count le.1 cmd,distance_count le.2 ref⟩

theorem after_bound (e : Environment) (h : History) (last : Bool) : Bounded (after e h last) := by
  cases last <;> trivial

theorem Step.bounded {s t : Stage} {pos : Nat} {bits : Bits}
    (step : Step pos s t bits) (ok : Bounded s) : Bounded t := by
  cases step with
  | init | head => trivial
  | empty | skip | raw | close => exact after_bound ..
  | codes loaded => exact Resume.loaded loaded
  | issue _ cmd _ _ _ => exact plan_bound ok cmd

theorem rank_cap {s : Stage} (ok : Bounded s) : s.rank ≤ 33587681 := by
  cases s <;> simp only [Stage.rank,Categories.rank] <;> try decide
  simp only [Bounded,counters,maxCount] at ok
  omega

end RCompress.Brotli.Resume
