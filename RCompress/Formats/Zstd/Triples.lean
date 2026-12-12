import RCompress.Formats.Zstd.Codes
import RCompress.Formats.Alphabet

namespace RCompress.Zstd.Seq
open Wire FSE

def Triple.Below (s : States) (ts : Tables) :=
  s.ll < 2^ts.ll.log ∧ s.off < 2^ts.off.log ∧ s.ml < 2^ts.ml.log

def TablesSized (ts : Tables) :=
  ts.ll.cells.size = 2^ts.ll.log ∧ ts.off.cells.size = 2^ts.off.log ∧
  ts.ml.cells.size = 2^ts.ml.log

def initBits (ts : Tables) (s : States) :=
  high ts.ll.log s.ll ++ high ts.off.log s.off ++ high ts.ml.log s.ml

def Initial (ts : Tables) (s : States) (bs : Bits) : Prop :=
  ∃ l o m, Prefix ts.ll.log s.ll l ∧ Prefix ts.off.log s.off o ∧
    Prefix ts.ml.log s.ml m ∧ bs = l ++ o ++ m

def readInit (ts : Tables) (bs : Bits) : Option (States × Bits) := do
  let (l,r) ← readHigh ts.ll.log bs
  let (o,r) ← readHigh ts.off.log r
  let (m,r) ← readHigh ts.ml.log r
  return (⟨l,o,m⟩,r)

def Carries (t : Table) (x s : Nat) : Prop :=
  ∃ band, t.cells[x]? = some ⟨s,band⟩

def Active (ts : Tables) (x s : States) : Prop :=
  Carries ts.ll x.ll s.ll ∧ Carries ts.off x.off s.off ∧ Carries ts.ml x.ml s.ml

def labels (ts : Tables) (x : States) : Option States := do
  let l ← ts.ll.cells[x.ll]?
  let o ← ts.off.cells[x.off]?
  let m ← ts.ml.cells[x.ml]?
  return ⟨l.symbol,o.symbol,m.symbol⟩

/-- The literal count, match length and offset value selected by codes s. -/
def Values (s : States) (q : Sequence) (bs : Bits) : Prop :=
  ∃ o m l, 2^s.off ≤ q.offset ∧ Prefix s.off (q.offset-2^s.off) o ∧
    Band.Extra matchBands s.ml q.length m.reverse ∧
    Band.Extra litBands s.ll q.literals l.reverse ∧ bs = o ++ m ++ l

/-- FSE state updates use LL, ML, OF order, unlike LL, OF, ML initialization. -/
def Moves (ts : Tables) (x s y : States) (bs : Bits) : Prop :=
  ∃ l m o, ts.ll.Edge x.ll s.ll y.ll l ∧ ts.ml.Edge x.ml s.ml y.ml m ∧
    ts.off.Edge x.off s.off y.off o ∧ bs = l ++ m ++ o

def update (ts : Tables) (x : States) (bs : Bits) : Option (States × Bits) := do
  let (_,l,r) ← ts.ll.step x.ll bs
  let (_,m,r) ← ts.ml.step x.ml r
  let (_,o,r) ← ts.off.step x.off r
  return (⟨l,o,m⟩,r)

variable {ts : Tables} {s x y : States} {bs rest : Bits} {q : Sequence}

theorem initial_encoding : Initial ts s bs ↔ s.Below ts ∧ bs = initBits ts s := by
  simp only [Initial, Triple.Below, prefix_iff, initBits]
  grind

theorem init_exact :
    readInit ts bs = some (s,rest) ↔ ∃ front, Initial ts s front ∧ bs = front ++ rest := by
  constructor
  · intro h
    simp only [readInit, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Prod.exists, readHigh_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_,_,⟨l,rfl⟩,_,_,⟨o,rfl⟩,_,_,⟨m,rfl⟩,rfl,rfl⟩ := h
    exact ⟨_,initial_encoding.mpr ⟨⟨l,o,m⟩,rfl⟩, by simp [initBits]⟩
  · rintro ⟨front,shape,rfl⟩
    obtain ⟨⟨l,o,m⟩,rfl⟩ := initial_encoding.mp shape
    simp [readInit,initBits,readHigh_emit l,readHigh_emit o,readHigh_emit m]

theorem labels_iff : labels ts x = some s ↔ Active ts x s := by
  constructor
  · intro h
    obtain ⟨⟨l,a⟩,e1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨o,b⟩,e2,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨m,c⟩,e3,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨⟨_,e1⟩,⟨_,e2⟩,⟨_,e3⟩⟩
  · rintro ⟨⟨_,l⟩,⟨_,o⟩,⟨_,m⟩⟩
    simp [labels,l,o,m]

theorem Active.fits (active : Active ts x s) (size : TablesSized ts) : x.Below ts := by
  obtain ⟨⟨_,l⟩,⟨_,o⟩,⟨_,m⟩⟩ := active
  rw [Triple.Below,← size.1,← size.2.1,← size.2.2]
  exact ⟨(Array.getElem?_eq_some_iff.mp l).choose, (Array.getElem?_eq_some_iff.mp o).choose,
    (Array.getElem?_eq_some_iff.mp m).choose⟩

theorem values_encoding :
    Values s q bs ↔ sized q ∧ 0 < q.offset ∧ s = codes q ∧ bs = extras q := by
  simp only [Values,prefix_iff,Band.extra_iff match_valid,Band.extra_iff lit_valid]
  constructor
  · rintro ⟨_,m,l,lo,⟨fit,rfl⟩,⟨low,high,meq,mr⟩,⟨_,limit,leq,lr⟩,rfl⟩
    have p := Nat.two_pow_pos s.off
    have oe := offset_bounds fit
    rw [Nat.add_sub_of_le lo] at oe
    have em := congrArg List.reverse mr
    have el := congrArg List.reverse lr
    rw [List.reverse_reverse] at em el
    refine ⟨by unfold sized; omega, by omega, ?_, ?_⟩
    · simp only [codes,oe,← meq,← leq]
    · simp [extras,oe,em,el]
  · rintro ⟨⟨l,m,n⟩,pos,rfl,rfl⟩
    obtain ⟨lo,fit⟩ := offset_fit pos
    refine ⟨_,(Band.tailBits matchBands q.length).reverse,(Band.tailBits litBands q.literals).reverse,
      lo,⟨fit,rfl⟩,⟨m,by omega,rfl,by simp⟩,⟨by omega,by omega,rfl,by simp⟩,rfl⟩

theorem values_exact :
    readExtras s bs = some (q,rest) ↔ ∃ a, Values s q a ∧ bs = a ++ rest := by
  rw [readExtras_iff]
  simp only [values_encoding]
  grind

theorem Carries.unique {t : Table} {i a b j : Nat}
    (active : Carries t i a) (move : t.Edge i b j bs) : a = b := by
  obtain ⟨_,x⟩ := active
  obtain ⟨_,y,_⟩ := move
  rw [x] at y
  cases y
  rfl

theorem update_iff (active : Active ts x s) :
    update ts x bs = some (y,rest) ↔ ∃ front, Moves ts x s y front ∧ bs = front ++ rest := by
  constructor
  · intro e
    obtain ⟨⟨l,l',r⟩,hl,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨⟨m,m',r'⟩,hm,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨⟨o,o',tail⟩,ho,e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    obtain ⟨_,el,rfl⟩ := Table.step_exact.mp hl
    obtain ⟨_,em,rfl⟩ := Table.step_exact.mp hm
    obtain ⟨_,eo,rfl⟩ := Table.step_exact.mp ho
    rw [← active.1.unique el] at el
    rw [← active.2.2.unique em] at em
    rw [← active.2.1.unique eo] at eo
    exact ⟨_,⟨_,_,_,el,em,eo,rfl⟩,by simp⟩
  · rintro ⟨_,⟨l,m,o,el,em,eo,rfl⟩,rfl⟩
    have step {t : Table} {i a j b} (edge : Table.Edge t i a j b) (suffix : Bits) :
        t.step i (b ++ suffix) = some (a,j,suffix) :=
      Table.step_exact.mpr ⟨_,edge,rfl⟩
    simp [update,step el,step em,step eo]

end RCompress.Zstd.Seq
