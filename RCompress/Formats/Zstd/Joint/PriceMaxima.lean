import RCompress.Formats.Zstd.Joint.PriceFactors

namespace RCompress.Zstd.Joined.Stored.Compact.Box
open RCompress.Zstd.Quotient

structure Corner where
  lit : Peak
  seq : Peak
  run : Peak
  deriving Repr, Inhabited

def corner (u : Bool) (i : Nat) (x y : Ledger) : Corner :=
  ⟨tariffPeak (litKind u) x.state.key.lit y.state.key.lit i,
    tariffPeak .sequences x.state.key.seq y.state.key.seq (i/3),
    pricePeak x.state.late y.state.late i⟩

def Corner.value (v : Corner) := v.lit.value+v.seq.value+v.run.value

def disadvantage (u : Bool) (x y : Ledger) (l c p : Nat) :=
  adjustment (litKind u) x.state.key.lit y.state.key.lit l +
    adjustment .sequences x.state.key.seq y.state.key.seq c +
    excess x.state.late y.state.late p

variable {x y : Ledger} {u : Bool} {i : Nat}

theorem le_iff (l c p : Nat) : (eval u x l c p).le (eval u y l c p) ↔
    (x.bits : Int) + disadvantage u x y l c p ≤ y.bits := by
  simp only [eval,Label.le,due,disadvantage,adjustment,excess]
  omega

theorem reaches (u : Bool) (i : Nat) (x y : Ledger) :
    let k := corner u i x y
    k.lit.pos ≤ i ∧ k.seq.pos ≤ i/3 ∧ k.run.pos ≤ i ∧
    k.value = disadvantage u x y k.lit.pos k.seq.pos k.run.pos := by
  obtain ⟨a,eq,_⟩ := tariffBest (litKind u) x.state.key.lit y.state.key.lit i
  obtain ⟨b,f,_⟩ := tariffBest .sequences x.state.key.seq y.state.key.seq (i/3)
  obtain ⟨c,h,_⟩ := priceBest x.state.late y.state.late i
  refine ⟨a,b,c,?_⟩
  simp only [Corner.value,corner,disadvantage,eq,f,h]

theorem bound {l c p : Nat} (a : l ≤ i) (b : c ≤ i/3) (d : p ≤ i) :
    disadvantage u x y l c p ≤ (corner u i x y).value := by
  exact Int.add_le_add (Int.add_le_add ((tariffBest ..).2.2 _ a)
    ((tariffBest ..).2.2 _ b)) ((priceBest ..).2.2 _ d)

def check (u : Bool) (i : Nat) (x y : Ledger) :=
  x.state.late.done == y.state.late.done &&
    decide ((x.bits : Int)+(corner u i x y).value ≤ y.bits)

theorem correct : check u i x y ↔ Lower u i x y := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Lower,le_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro low l hl c hc p hp
    exact Int.le_trans (Int.add_le_add_left (bound hl hc hp) _) low
  · intro all
    obtain ⟨hl,hc,hp,hit⟩ := reaches u i x y
    rw [hit]
    exact all _ hl _ hc _ hp

theorem counter (status : x.state.late.done = y.state.late.done)
    (no : check u i x y = false) :
    let k := corner u i x y
    ¬(eval u x k.lit.pos k.seq.pos k.run.pos).le (eval u y k.lit.pos k.seq.pos k.run.pos) := by
  intro k yes
  have hit := (le_iff ..).mp yes
  change (x.bits : Int) + disadvantage u x y _ _ _ ≤ y.bits at hit
  have att := (reaches u i x y).2.2.2
  have accept : check u i x y := by
    rw [check,Bool.and_eq_true,decide_eq_true_eq,att]
    exact ⟨beq_iff_eq.mpr status,hit⟩
  rw [no] at accept;contradiction

end RCompress.Zstd.Joined.Stored.Compact.Box
