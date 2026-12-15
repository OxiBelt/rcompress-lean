import RCompress.Formats.Container.SavingsEnvelope
import RCompress.Formats.Container.PlacementCursor

namespace RCompress.Container.Placement.Joint
open RCompress.Container.Stream RCompress.Container.Stream.Pressure

/-- Header mass, peak while accumulating, peak while discharging.
    The two peaks include both endpoints. -/
structure Span where
  mass : Nat
  past : Nat
  future : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

def Span.Valid (x : Span) := x.mass ≤ x.past ∧ x.mass ≤ x.future

def empty : Span := ⟨0,0,0⟩

def atom (r : Reader) (a : Located) : Span :=
  let w := Trade.weight a
  let cost := r.pay a.chunk
  ⟨w,max w cost,w+cost⟩

def join (x y : Span) : Span :=
  ⟨x.mass+y.mass,max x.past (x.mass+y.past),max (x.future+y.mass) y.future⟩

theorem emptyOK : empty.Valid := ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem single (r : Reader) (a : Located) : (atom r a).Valid :=
  ⟨Nat.le_max_left ..,Nat.le_add_right ..⟩

theorem closed {x y : Span} (a : x.Valid) (b : y.Valid) : (join x y).Valid := by
  simp only [Span.Valid,join] at *
  omega

theorem left {x : Span} (h : x.Valid) : join empty x = x := by
  cases x
  simp only [join,empty,Span.Valid,Span.mk.injEq] at *
  omega

theorem right {x : Span} (h : x.Valid) : join x empty = x := by
  cases x
  simp only [join,empty,Span.Valid,Span.mk.injEq] at *
  omega

theorem associative (x y z : Span) : join (join x y) z = join x (join y z) := by
  simp only [join,Span.mk.injEq]
  omega

def tally (r : Reader) : List Located → Span
  | [] => empty
  | x::xs => join (atom r x) (tally r xs)

theorem valid (r : Reader) (xs : List Located) : (tally r xs).Valid := by
  induction xs with
  | nil => exact emptyOK
  | cons a _ ih => exact closed (single r a) ih

theorem measure (r : Reader) (xs : List Located) :
    (tally r xs).mass = Trade.mass xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [tally,join,Trade.mass_cons];exact congrArg (Trade.weight a+·) ih

theorem concat (r : Reader) (xs ys : List Located) :
    tally r (xs++ys) = join (tally r xs) (tally r ys) := by
  induction xs with
  | nil => exact (left (valid ..)).symm
  | cons a xs ih => rw [List.cons_append,tally,tally,ih,associative]

theorem relocated (r : Reader) (xs : List Located) (n : Nat) :
    tally r (xs.map (slide n)) = tally r xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have eq : Trade.weight (slide n a) = Trade.weight a := by
      simp only [slide,Trade.weight,Located.entry]
      cases a.chunk.value <;> rfl
    rw [List.map_cons,tally,tally,ih,atom,atom,eq]
    rfl

end RCompress.Container.Placement.Joint

namespace RCompress.Container.Placement.Joint
open RCompress.Container.Stream.Pressure

theorem pastCons (r : Reader) (a : Located) (xs : List Located) :
    (tally r (a::xs)).past =
      max (r.pay a.chunk) (Trade.weight a+(tally r xs).past) := by
  simp only [tally,join,atom];omega

theorem futureCons (r : Reader) (a : Located) (xs : List Located) :
    (tally r (a::xs)).future =
      max (Trade.mass (a::xs)+r.pay a.chunk) (tally r xs).future := by
  rw [tally,join,Trade.mass_cons,atom]
  simp only [measure];omega

theorem monotone (r : Reader) {xs ys : List Located} (sub : xs.Sublist ys) :
    (tally r xs).past ≤ (tally r ys).past ∧ (tally r xs).future ≤ (tally r ys).future := by
  induction sub with
  | slnil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons a sub ih => rw [pastCons,futureCons];omega
  | cons_cons a sub ih =>
    have h := Trade.mass_le sub
    rw [pastCons,pastCons,futureCons,futureCons,Trade.mass_cons,Trade.mass_cons]
    omega

theorem snoc (r : Reader) (xs : List Located) (x : Located) :
    tally r (xs++[x]) = join (tally r xs) (atom r x) := by
  rw [concat,tally,tally,right (single ..)]

def push (r : Reader) (z : Span) (x : Located) := join z (atom r x)

def pop (r : Reader) (x : Located) (z : Span) := join (atom r x) z

theorem extend (r : Reader) (xs ys : List Located) :
    ys.foldl (push r) (tally r xs) = tally r (xs++ys) :=
  online (push r) (tally r) (fun a b => (snoc r a b).symm) xs ys

theorem first (r : Reader) (xs : List Located) :
    xs.foldl (push r) empty = tally r xs := extend r [] xs

theorem second (r : Reader) (xs : List Located) :
    xs.foldr (pop r) empty = tally r xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.foldr_cons,ih];rfl

end RCompress.Container.Placement.Joint

namespace RCompress.Container.Placement.Joint

/-- Observers return both directional peaks after an arbitrary valid
    summary is attached on the right. No wire feasibility is assumed. -/
def Interchangeable (x y : Span) := ∀ z, z.Valid →
    (join x z).past = (join y z).past ∧ (join x z).future = (join y z).future

theorem observable {x y : Span} (a : x.Valid) (b : y.Valid) :
    Interchangeable x y ↔ x = y := by
  constructor
  · intro test
    have atZero := test empty emptyOK
    rw [right a,right b] at atZero
    let q := max x.past y.past
    have withTail := (test ⟨0,q,q⟩ ⟨Nat.zero_le _,Nat.zero_le _⟩).1
    simp only [join,q] at withTail
    have eq : x.mass = y.mass := by omega
    rcases x with ⟨_,_,_⟩
    rcases y with ⟨_,_,_⟩
    simp only [Span.mk.injEq] at *
    exact ⟨eq,atZero⟩
  · rintro rfl _ _
    exact ⟨rfl,rfl⟩

end RCompress.Container.Placement.Joint
