import RCompress.Formats.Deflate.BindOptions

namespace RCompress.Deflate.Bind
open Wire LZ Context Inspect

/-- A standard zlib stream plus a separate list of values. Concatenation
    of the two fields is outside the zlib grammar. -/
structure Bundle where
  wire : Bytes
  side : Bytes
  deriving BEq,Repr

def View.newDict (s : View) := chooseDict s.tokens s.keys

def View.newHead (s : View) :=
  tune (Credit.bill s.tokens).reach s.header.level s.newDict.isSome

def View.issue (s : View) : Bundle :=
  let values := s.keys
  let dict := chooseDict s.tokens values
  let head := tune (Credit.bill s.tokens).reach s.header.level dict.isSome
  ⟨bodyFor head dict s.info s.raw,values⟩

def send (supplied : Option Bytes) (refill k : Nat) (bs : Bytes) :=
  (read supplied refill k bs).map View.issue

variable {supplied : Option Bytes} {refill k : Nat} {bs xs : Bytes} {s : View}

theorem Source.ready (a : Source supplied k bs s xs) :
    s.newHead.Valid ∧ Stream .complete s.newHead.window (s.newDict.getD []) xs s.raw ∧
    ∀ z : Zlib.Header, ∀ h out, Stream .complete z.window h out s.raw →
      s.newHead.info ≤ z.info ∧ s.newHead.window ≤ z.window :=
  tuned a.parsed a.grammar a.replace

theorem Source.sends (a : Source supplied k bs s xs) :
    Zlib.Stream s.newDict xs s.issue.wire := by
  change Zlib.Stream _ xs (bodyFor s.newHead s.newDict s.info s.raw)
  rw [a.values]
  apply emitZlib a.ready.1
  · exact fun e => e
  · have eq : preset s.newDict s.newHead.preset = s.newDict := by
      change preset s.newDict s.newDict.isSome = s.newDict
      cases s.newDict <;> rfl
    rw [eq];exact a.ready.2.1

theorem Source.measured (a : Source supplied k bs s xs) :
    s.issue.side.length = (Credit.indices s.tokens).length ∧
    (s.newDict.getD []).length = (Credit.bill s.tokens).seed ∧
    (Credit.bill s.tokens).seed ≤ min s.history.length 32768 := by
  refine ⟨?_,?_,Nat.le_min.mpr ⟨(Credit.possible.mp ⟨_,a.parse⟩).2.1,a.small⟩⟩
  · change s.keys.length = _
    rw [a.packed,Credit.pack_size]
  · rw [View.newDict,chooseDict]
    split
    next zero => exact zero.symm
    next => exact Credit.inflate_size ..

theorem Source.keeps (a : Source supplied k bs s xs) (refill : Nat) :
    zlib s.newDict refill k s.issue.wire = some (⟨s.newHead,s.info,s.raw⟩,[]) := by
  have eq : preset s.newDict s.newHead.preset = s.newDict := by
    change preset s.newDict s.newDict.isSome = s.newDict
    cases s.newDict <;> rfl
  exact zlib_iff.mpr ⟨a.ready.1,(fun e => e),(List.append_nil _).symm,
    _,by rw [eq];exact a.ready.2.1,a.length,a.values.symm⟩

end RCompress.Deflate.Bind
