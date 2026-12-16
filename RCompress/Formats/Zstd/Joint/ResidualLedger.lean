import RCompress.Formats.Zstd.Joint.ResidualTransition
import RCompress.Formats.Zstd.Joint.BitTariff

namespace RCompress.Zstd.Joined.Stored.Compact
open LZ

def litKind (u : Bool) : Kind := if u then .constant else .raw

theorem lit_fee (u : Bool) (n : Nat) : (litKind u).meter.pay n = 8*header u n := by
  cases u <;> exact lit_value _ _

def dl : Token → Nat
  | .lit _ => 1
  | .copy .. => 0

def ds : Token → Nat
  | .lit _ => 0
  | .copy .. => 1

theorem lit_grows (t : Token) (ts : List Token) :
    (Group.pool (t::ts)).length = (Group.pool ts).length + dl t := by cases t <;> rfl

theorem seq_grows (t : Token) (ts : List Token) :
    count (t::ts) = count ts + ds t := by cases t <;> rfl

def paid (u : Bool) (ts : List Token) :=
  8*header u (Group.pool ts).length + overhead (count ts)

structure Key where
  lit : Option Nat
  seq : Option Nat
  deriving Repr, BEq, DecidableEq, Inhabited

def classify (u : Bool) (i l s : Nat) : Key :=
  ⟨(litKind u).code i l,Kind.sequences.code (i/3) s⟩

def signature (u : Bool) (i : Nat) (ts : List Token) : Key :=
  classify u i (Group.pool ts).length (count ts)

def deposit (u : Bool) (i : Nat) (t : Token) (k : Key) : Key × Nat :=
  let lit := (litKind u).advance k.lit (dl t) i
  let seq := Kind.sequences.advance k.seq (ds t) (i/3)
  (⟨lit.1,seq.1⟩,lit.2+seq.2)

/-- This inequality is why the remaining sequence horizon can shrink
    three times as fast as the literal horizon. -/
def Sized (t : Token) := 3 * ds t ≤ t.size

theorem safe {t : Token} {h v : Bytes} (legal : Step Group.limits h t v) : Sized t := by
  cases t with
  | lit => exact Nat.zero_le _
  | copy d n => exact legal.1.2.2.1

theorem space (i : Nat) {t : Token} (enough : Sized t) :
    dl t + i ≤ i+t.size ∧ ds t + i/3 ≤ (i+t.size)/3 := by
  unfold Sized at enough
  cases t <;> simp only [dl,ds,Token.size] at * <;> omega

theorem exact (u : Bool) (i : Nat) {t : Token} (enough : Sized t) (ts : List Token) :
    let r := deposit u i t (signature u (i+t.size) ts)
    r.1 = signature u i (t::ts) ∧ paid u ts + r.2 = paid u (t::ts) := by
  obtain ⟨one,two⟩ := space i enough
  have ⟨left,a⟩ := (litKind u).consistent (Group.pool ts).length one
  have ⟨right,b⟩ := Kind.sequences.consistent (count ts) two
  rw [lit_fee,lit_fee] at a
  change seqMeter.pay _ + _ = seqMeter.pay _ at b
  rw [seq_value,seq_value] at b
  simp only [deposit,signature,classify,paid,lit_grows,seq_grows,left,right,true_and]
  omega

end RCompress.Zstd.Joined.Stored.Compact
