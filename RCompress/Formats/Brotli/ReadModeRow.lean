import RCompress.Formats.Brotli.ReadSection

namespace RCompress.Brotli.Bridge
open Wire Resize

def readRow (e : Environment) (pos : Nat) (h : History) (credit : Nat) (bs : Bits) :
    Option (Parsed (Bool × Row)) := do
  let ((head,a),tail) ← header.verbatim.run bs
  if head.size ≤ credit then
    let part ← readSection e (pos+a.length) h head.kind tail
    return ⟨(head.last,⟨a,part.value⟩),part.output,part.rest,part.demand⟩
  else none

variable {e : Environment} {h out : History} {pos k : Nat} {row : Row} {last : Bool}
  {bs : Bits} {ss : List Site} {res : Parsed (Bool × Row)}

theorem Block.read (yes : Block e h last out row ss)
    (credit : out.bytes.size ≤ h.bytes.size+k) (pos : Nat) (rest : Bits) :
    readRow e pos h k (row.bits e.large pos ++ rest) = some ⟨(last,row),out,rest,bound ss⟩ := by
  cases yes with
  | @part head a _ sec _ tag data =>
    have len := Payload.size (head := head) (data.erase 0)
    have fit : head.size ≤ k := by omega
    have valid : header.verbatim.accepts (head,a) a := ⟨tag,rfl⟩
    simp only [readRow,Row.bits,List.append_assoc,Grammar.run_append _ valid,
      Option.bind_eq_bind,Option.bind_some,fit,↓reduceIte,data.read,Option.pure_def]

theorem readRow_sound (got : readRow e pos h k bs = some res) :
    res.output.bytes.size ≤ h.bytes.size + k ∧
    ∃ ss, Block e h res.value.1 res.output res.value.2 ss ∧
    bs = res.value.2.bits e.large pos ++ res.rest ∧ res.demand = bound ss := by
  obtain ⟨⟨⟨tag,a⟩,tail⟩,head,more⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨valid,rfl⟩ := Grammar.verbatim_iff.mp head
  dsimp only at more
  split at more
  next room =>
    obtain ⟨part,read,done⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨ss,ok,eq,peak⟩ := readSection_sound read
    have len := Payload.size (head := tag) (ok.erase 0)
    cases done
    refine ⟨?_,ss,.part valid ok,?_,peak⟩
    · dsimp only; omega
    · dsimp only [Row.bits]; rw [eq,List.append_assoc]
  next => contradiction

/-- Keep the entire recovered row, including spellings and padding
    policy, when changing the decoder environment. -/
theorem reread (got : readRow e pos h k bs = some res) {w : Nat}
    (agree : min e.window res.demand = min w res.demand)
    (b : Bool) (q : Nat) (tail : Bits) :
    readRow (reframe e w b) q h k (res.value.2.bits b q ++ tail) =
      some {res with rest := tail} := by
  obtain ⟨room,ss,step,_,peak⟩ := readRow_sound got
  rw [peak] at agree
  have ok := step.move (characterize.mpr agree) b
  have yes := ok.read room q tail
  rw [← peak] at yes
  exact yes

end RCompress.Brotli.Bridge
