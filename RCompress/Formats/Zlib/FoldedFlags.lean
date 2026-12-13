import RCompress.Formats.Zlib.Bare

namespace RCompress.Zlib.Opening.Direct
open Wire

def accepts (e : Fin 8) (b : UInt8) := (256*(lead e).toNat+b.toNat)%31 = 0

def key (b : UInt8) := b.toNat%32 + b.toNat/32
def residue (e : Fin 8) := 29 - 4*e.val

def folded (e : Fin 8) (b : UInt8) :=
  let u := key b
  let k := residue e
  u == k || u == k+31

theorem small (b : UInt8) : key b < 39 := by
  have := b.toNat_lt
  unfold key;omega

theorem folded_exact (e : Fin 8) (b : UInt8) : folded e b = true ↔ accepts e b := by
  have x := e.isLt
  have y := b.toNat_lt
  simp only [folded,key,residue,Bool.or_eq_true,beq_iff_eq,accepts,lead_ok]
  omega

/-- Eight is the reject value. There is at most one active window
    exponent for any flag byte. -/
def inverse (u : Nat) :=
  if u ≤ 29 ∧ u%4 = 1 then (29-u)/4
  else if u = 32 ∨ u = 36 then (60-u)/4 else 8

theorem hit (e : Fin 8) {u : Nat} (bound : u < 39) :
    inverse u = e.val ↔ u = residue e ∨ u = residue e + 31 := by
  have := e.isLt
  unfold inverse residue
  split <;> first | omega | (split <;> omega)

theorem answer (e : Fin 8) (b : UInt8) : inverse (key b) = e.val ↔ accepts e b := by
  rw [hit _ (small _),← folded_exact];simp [folded]

theorem unique {e f : Fin 8} {b : UInt8} (x : accepts e b) (y : accepts f b) : e = f :=
  Fin.ext (((answer e b).mpr x).symm.trans ((answer f b).mpr y))

def compact := ((List.range 39).map inverse).toArray
def direct := ((List.range 256).map fun i => inverse (i%32+i/32)).toArray

inductive Method
  | arithmetic
  | split
  | smallTable
  | fullTable
  deriving Repr, DecidableEq

def test : Method → Fin 8 → UInt8 → Bool
  | .arithmetic,e,b => (256*(lead e).toNat+b.toNat)%31 == 0
  | .split,e,b => folded e b
  | .smallTable,e,b => compact[key b]?.getD 8 == e.val
  | .fullTable,e,b => direct[b.toNat]?.getD 8 == e.val

theorem table_size : compact.size = 39 ∧ direct.size = 256 := by simp [compact,direct]

theorem test_ok (m : Method) (e : Fin 8) (b : UInt8) : test m e b = true ↔ accepts e b := by
  cases m with
  | arithmetic => simp [test,accepts]
  | split => exact folded_exact ..
  | smallTable =>
    rw [test,compact,List.getElem?_toArray,List.getElem?_map,List.getElem?_range (small b)]
    simpa using answer e b
  | fullTable =>
    rw [test,direct,List.getElem?_toArray,List.getElem?_map,List.getElem?_range b.toNat_lt]
    simpa [key] using answer e b

def testFlag (m : Method) (id : Option Bytes) (e : Fin 8) (b : UInt8) :=
  if test m e b then enter id ⟨e,decide (b.toNat/32%2 = 1)⟩ else .reject

theorem flag_eq (m : Method) (id : Option Bytes) (e : Fin 8) (b : UInt8) :
    testFlag m id e b = checkFlag id e b := by
  have bound := e.isLt
  have leadTest : (lead e).toNat%16 = 8 ∧ (lead e).toNat/16 ≤ 7 := by rw [lead_ok];omega
  have same : (lead e).toNat/16%8 = e.val := by rw [lead_ok];omega
  have testEq := test_ok m e b
  unfold accepts at testEq
  simp only [testFlag,testEq,checkFlag,Header.read,leadTest.1,leadTest.2,true_and]
  split
  · simp only [settings,same,Fin.eta]
  · rfl

def fast (m : Method) (id : Option Bytes) : Scanner Phase Settings :=
  { reader id with next := fun s b => match s with
      | .flags e => testFlag m id e b
      | _ => (reader id).next s b }

theorem fast_eq (m : Method) (id : Option Bytes) : fast m id = reader id := by
  have step : (fast m id).next = (reader id).next := by
    funext s b
    cases s with
    | flags e => exact flag_eq m id e b
    | _ => rfl
  exact congrArg (fun f => Scanner.mk (reader id).start f) step

end RCompress.Zlib.Opening.Direct
