import RCompress.Cost.ReadyArray

namespace RCompress.Brotli.Micro.Space
open Wire Rolling

variable {sent : Bytes} {k q : Nat} {t : Tail} {b : Bank} {h : History} {e : Environment}
  {x : UInt8} {a : Category} {op : Resume.Effect} {bs : Bits}

theorem letter (wide : 2 ≤ t.env.window) (short : b.tape.out.size < q) (bs : Bits) :
    Safe q (readOne q t b bs) := by
  rw [readOne];split
  · exact ⟨⟨wide,short⟩,trivial⟩
  · refine kick_ok ?_ ?_ _;exact wide
    simp [Node.out,Node.stored,Bank.add,LZ.Tape.out_size]
    omega

theorem ref (wide : 2 ≤ t.env.window) (short : b.tape.out.size < q)
    (ok : b.Valid (capacity t.env) sent h) (bs : Bits) :
    Safe q (afterInsert q t b bs) := by
  rw [afterInsert];split
  · exact ⟨wide,short⟩
  · split
    · exact ⟨⟨wide,short⟩,trivial⟩
    next hit =>
      split
      · trivial
      next got =>
        simp only [pay];split
        · exact ship wide short _
        next tiny =>
          rw [ok.size] at got
          obtain ⟨_,good,pos,_⟩ := checked got
          refine kick_ok ?_ ?_ _;exact wide
          simp only [Node.out,Node.stored,Request.immediate,State.stored,adjusted ok good pos]
          omega

theorem noInsertion {c : Coding} {s : Categories} {n : Nat} {ins : Instruction}
    {new old : UInt8} {recent : Recent} {r : Bits}
    (got : (instruction e.context c s recent new old n).run bs = some (ins,r)) :
    ∃ cmd i tail, (Brotli.command c s.commands).run bs = some ((cmd,i),tail) ∧
      cmd.insert ≤ n ∧ ins.literals.length = cmd.insert := by
  rw [instruction,Grammar.run_bind] at got
  obtain ⟨⟨⟨cmd,i⟩,left⟩,hit,more⟩ := Option.bind_eq_some_iff.mp got
  dsimp only at more;split at more
  · contradiction
  refine ⟨_,_,_,hit,by omega,?_⟩
  rw [Grammar.run_bind] at more
  obtain ⟨⟨out,_⟩,read,endAt⟩ := Option.bind_eq_some_iff.mp more
  have count : out.bytes.length = cmd.insert := by simpa using literals_count read
  dsimp only at endAt
  split at endAt
  · cases endAt;exact count
  rw [Grammar.run_bind] at endAt
  obtain ⟨⟨⟨_,_⟩,_⟩,_,eq⟩ := Option.bind_eq_some_iff.mp endAt
  cases eq;exact count

theorem sameHead {f : Bool} {c : Coding} {s : Categories} {n : Nat} {ins : Instruction}
    (wide : 2 ≤ e.window) (short : b.tape.out.size < q)
    (ok : b.Valid (capacity e) sent h) (none : ins.literals.length = 0) (bs r : Bits) :
    Safe q (existing q (Quota.propose k q e b f c s n ins bs r)) := by
  simp only [Quota.propose]
  split
  · cases ready : Resume.prepare e b.size n ins with
    | none => exact ⟨⟨wide,short⟩,trivial⟩
    | some effect =>
      dsimp only
      split
      · split
        · apply ship wide
          simpa [Bank.add,LZ.Tape.out_size,none] using short
        next tiny =>
          have room := permitted ready
          rw [ok.size] at room
          have fresh := ok.add ins.literals
          have valid : access e (h.put ins.literals).bytes.size effect := by simpa [History.put]
          refine kick_ok ?_ ?_ _;exact wide
          simp only [Node.out,Node.stored,State.stored,adjusted fresh valid (nonzero ready)]
          simp only [Bank.add,LZ.Tape.out_size]
          omega
      · exact ⟨⟨wide,short⟩,trivial⟩
  · exact ⟨⟨wide,short⟩,trivial⟩

theorem positive (wide : 2 ≤ e.window) (short : b.tape.out.size < q)
    (ok : b.Valid (capacity e) sent h) (f : Bool) (c : Coding) (s : Categories) (n : Nat) (bs : Bits) :
    Safe q (engage k q (.body e b f c s (n+1)) bs) := by
  have fallback
      (no : ∀ cmd i r, (Brotli.command c s.commands).run bs = some ((cmd,i),r) →
          cmd.insert ≤ n+1 → cmd.insert = 0) :
      Safe q (existing q (Quota.event k q (.body e b f c s (n+1)) bs)) := by
    rw [Quota.event]
    cases got : (instruction e.context c s b.recent (b.prior 1) (b.prior 2) (n+1)).run bs with
    | none => exact ⟨⟨wide,short⟩,trivial⟩
    | some pair =>
      obtain ⟨ins,r⟩ := pair
      obtain ⟨cmd,i,tail,read,fit,len⟩ := noInsertion got
      exact sameHead wide short ok (len.trans (no _ _ _ read fit)) _ _
  simp only [engage]
  cases cmd : (Brotli.command c s.commands).run bs with
  | none => exact fallback (by simp [cmd])
  | some pair =>
    obtain ⟨⟨word,i⟩,r⟩ := pair
    dsimp only
    split
    · exact ⟨wide,short⟩
    next denied =>
      apply fallback
      intro a y z read cap
      rw [cmd] at read
      cases read;omega

end RCompress.Brotli.Micro.Space
