import RCompress.Formats.Deflate.AliasCodes

namespace RCompress.Deflate.Variant.Dual
open LZ Wire RCompress.Deflate.Dynamic

def choice (ts : List Token) := decide ((trial ts true).length < (trial ts false).length)
def winner (ts : List Token) := trial ts (choice ts)
def bytes (ts : List Token) := pack (winner ts)
def strict (ts : List Token) := pack (original ts)

def switch (ts : List Token) := decide ((bytes ts).length < (strict ts).length)

def encode (ts : List Token) :=
  if switch ts then bytes ts else strict ts

theorem lower (ts : List Token) (f : Bool) : (winner ts).length ≤ (trial ts f).length := by
  unfold winner choice
  cases f <;> cases h : decide ((trial ts true).length < (trial ts false).length) <;>
    simp only [decide_eq_true_eq,decide_eq_false_iff_not] at h <;> omega

variable {ts : List Token} {f : Bool} {head bits : Bits} {h out tail : Bytes} {k : Nat}

theorem best (headOk : HeaderSpec .complete (Learn.book f ts) head)
    (bodyOk : Events (Learn.book f ts).ll (Learn.book f ts).dd ts bits) :
    (winner ts).length ≤ (close head bits).length :=
  Nat.le_trans (lower ts f) (compete headOk bodyOk)

theorem strict_bound (valid : Ready fixedLL fixedD ts) :
    (bytes ts).length ≤ (strict ts).length := by
  have le := Nat.le_trans (lower ts false) (strict_le valid)
  rw [bytes,strict,pack_length,pack_length];omega

theorem size (valid : Ready fixedLL fixedD ts) : (encode ts).length = (bytes ts).length := by
  have le := strict_bound valid
  simp only [encode,switch,decide_eq_true_eq]
  split
  · rfl
  · omega

theorem padded (headOk : HeaderSpec .complete (Learn.book f ts) head)
    (bodyOk : Events (Learn.book f ts).ll (Learn.book f ts).dd ts bits) :
    (encode ts).length ≤ (pack (close head bits)).length := by
  have le := best headOk bodyOk
  rw [size (Repair.fallback bodyOk),bytes,pack_length,pack_length]
  omega

theorem single {b : Books} (bit : Section .complete 0 true (.coded b head ts) bits)
    (valid : Expands limits h ts out) : File .complete 32768 h out (pack bits) := by
  refine ⟨_,(Script.last bit).pack,?_⟩
  rw [one]
  exact valid

theorem file (valid : Expands limits h ts out) : File .complete 32768 h out (encode ts) := by
  rw [encode]
  split
  · exact single (legal (fixed_ready valid) _) valid
  · exact single (ordinary (fixed_ready valid)) valid

theorem roundtrip (valid : Expands limits h ts out) (room : out.length ≤ k) (tail : Bytes) :
    receive .complete 32768 h k (encode ts++tail) = some (out,tail) :=
  file_iff.mpr ⟨room,_,file valid,rfl⟩

end RCompress.Deflate.Variant.Dual
