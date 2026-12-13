import RCompress.Pipeline.MicroSignal

namespace RCompress.Brotli.Micro
open Wire Rolling

def Tail.letter (t : Tail) (b : Bank) :=
  next t.env.context t.tables t.cats.literals (b.prior 1) (b.prior 2)

def readOne (q : Nat) (t : Tail) (b : Bank) (bs : Bits) :=
  match (t.letter b).run bs with
  | none => Signal.stop (.inner t b) bs
  | some ((x,a),r) => kick q (.inner (t.advance a) (b.add [x])) r

variable {sent : Bytes} {t : Tail} {b : Bank} {h : History} {k : Nat} {bs : Bits}

theorem letter_eq (ok : b.Valid (capacity t.env) sent h) : t.letter b = t.read h := by
  rw [Tail.letter,Tail.read,ok.prior 1 (by unfold capacity;omega),
    ok.prior 2 (by unfold capacity;omega)]

theorem one (ok : b.Valid (capacity t.env) sent h)
    (fit : h.bytes.size+t.remaining+t.budget ≤ k) (live : 0 < t.remaining) (q : Nat) (bs : Bits) :
    Correct k q sent (Future k (.inner t h) bs) (score k (.inner t b) bs) (readOne q t b bs) := by
  rw [readOne,letter_eq ok]
  cases hit : (t.read h).run bs with
  | none => exact ⟨_,.inner ok fit,rfl,wait live hit k⟩
  | some pair =>
    obtain ⟨⟨x,a⟩,r⟩ := pair
    have more := ok.add [x]
    have safe : Sim k sent (.inner (t.advance a) (b.add [x])) (.inner (t.advance a) (h.put [x])) :=
      .inner more (by simp [Tail.advance,History.put];omega)
    refine proceed safe (funext (fun xs => keep live hit k (unpack xs))) ?_ q
    have len := Grammar.consumed hit
    exact Prod.Lex.left _ _ (by simp [Node.stored,ok.size,more.size,History.put];omega)

end RCompress.Brotli.Micro
