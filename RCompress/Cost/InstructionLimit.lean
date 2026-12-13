import RCompress.Cost.ReferenceLimit
import RCompress.Core.ReadLimit

namespace RCompress.Brotli.Limit
open Wire

variable {s : Categories} {c : Coding} {bs r : Bits} {k : Nat}
  {e : Environment} {h : History} {op : Instruction}

theorem planRead (trees : Table c) (cats : Caps s)
    (hit : (plan e c s h k).run bs = some (op,r)) :
    Caps op.categories ∧ ∃ cmd i tail,
      (command c s.commands).run bs = some ((cmd,i),tail) ∧
      cmd.insert ≤ k ∧ (cmd.insert = 0 → bs.length ≤ fullCommand c.params+r.length) := by
  rw [plan,instruction,Grammar.run_bind] at hit
  obtain ⟨⟨⟨q,i⟩,data⟩,read,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,fast,updated⟩ := commandBits trees cats.commands read
  dsimp only at more;split at more
  · contradiction
  next fit =>
    rw [Grammar.run_bind] at more
    obtain ⟨⟨ins,w⟩,letters,after⟩ := Option.bind_eq_some_iff.mp more
    have price := symbol trees cats.literals letters
    dsimp only at after;split at after
    next =>
      cases after
      exact ⟨⟨price.2,updated,cats.distances⟩,_,_,_,read,by omega,by
        intro zero;have := fast zero;unfold fullCommand;omega⟩
    next =>
      rw [Grammar.run_bind] at after
      obtain ⟨⟨⟨v,d⟩,left⟩,ref,done⟩ := Option.bind_eq_some_iff.mp after
      cases done
      have len := refBits trees cats.distances ref
      exact ⟨⟨price.2,updated,len.2⟩,_,_,_,read,by omega,by
        intro zero;have := fast zero;unfold fullCommand;omega⟩

def Missing (c : Coding) (s : Categories) (k : Nat) (bits : Bits) :=
  ∀ cmd i rest, (command c s.commands).run bits = some ((cmd,i),rest) →
    ¬(0 < cmd.insert ∧ cmd.insert ≤ k)

theorem blocked {extra : Bits} (trees : Table c) (cats : Caps s)
    (miss : Missing c s k bs)
    (hit : (plan e c s h k).run (bs++extra) = some (op,r))
    (later : r.length < extra.length) :
    bs.length < fullCommand c.params := by
  obtain ⟨_,q,i,tail,tag,fit,cap⟩ := planRead trees cats hit
  by_cases zero : q.insert = 0
  · have := cap zero;rw [List.length_append] at this;omega
  · have price := (commandBits trees cats.commands tag).1
    have incomplete : (command c s.commands).run bs = none := by
      cases parsed : (command c s.commands).run bs with
      | none => rfl
      | some v =>
        obtain ⟨⟨cmd,a⟩,more⟩ := v
        obtain ⟨_,seen,rfl⟩ := (Grammar.run_iff ..).mp parsed
        rw [List.append_assoc,Grammar.run_append _ seen] at tag
        cases tag
        exact False.elim (miss _ _ _ parsed ⟨Nat.pos_of_ne_zero zero,fit⟩)
    obtain ⟨_,accepted,eq⟩ := (Grammar.run_iff ..).mp tag
    have beyond := Grammar.incomplete incomplete accepted eq
    have size := congrArg List.length eq
    simp only [List.length_append] at size price
    unfold fullCommand referenceBits;omega

end RCompress.Brotli.Limit
