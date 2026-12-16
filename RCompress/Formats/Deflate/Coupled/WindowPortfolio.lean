import RCompress.Formats.Deflate.Coupled.WindowSummary

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

inductive Program where
  | stored
  | fixedOnly
  | packed (a : Window)
  deriving Repr, DecidableEq

def Program.writes (p : Program) (xs : Bytes) : Bytes :=
  match p with
  | .stored => Deflate.store xs
  | .fixedOnly => fixed xs
  | .packed a => (store a xs).toList

def Program.admitted (p : Program) (xs : Bytes) :=
  match p with
  | .stored | .fixedOnly => True
  | .packed a => Within a xs

def Program.price (p : Program) (s : Summary) :=
  match p with
  | .stored => s.n+5*max 1 ((s.n+65534)/65535)
  | .fixedOnly => s.n+(17+s.tall)/8
  | .packed a => (tier a).bytes+s.n/2+1

def compareAt (s : Summary) (preferNew : Bool) (u v : Program) :=
  if v.price s < u.price s ∨ (preferNew ∧ v.price s = u.price s) then v else u

def decideAt (s : Summary) (preferNew : Bool) :=
  let base := compareAt s preferNew .stored .fixedOnly
  match chooseFrom s.windows with
  | some a => compareAt s preferNew base (.packed a)
  | none => base

def dispatch (xs : Bytes) (preferNew : Bool) := decideAt (measure xs) preferNew
def write (xs : Bytes) (preferNew : Bool) := (dispatch xs preferNew).writes xs

theorem priced (p : Program) (xs : Bytes) :
    p.price (measure xs) = (p.writes xs).length := by
  rw [measure_eq]
  cases p with
  | stored => exact (Deflate.store_size xs).symm
  | fixedOnly => exact (fixedLen xs).symm
  | packed a => simp [Program.writes,Program.price,(allocation a xs).1]

theorem accepted {p : Program} {xs : Bytes} (h : p.admitted xs) :
    Stream .complete 32768 [] xs (p.writes xs) := by
  cases p with
  | stored => exact Deflate.store_valid ..
  | fixedOnly => exact fixedValid xs
  | packed a =>
    rw [Program.writes,materialized]
    exact legal h

theorem selected (xs : Bytes) (tie : Bool) : (dispatch xs tie).admitted xs := by
  have both {u v : Program} (s : Summary) (p : u.admitted xs) (q : v.admitted xs) :
      (compareAt s tie u v).admitted xs := by unfold compareAt;split <;> assumption
  simp only [dispatch,decideAt,measure_eq]
  split
  next a h =>
    apply both
    · exact both _ (by trivial) (by trivial)
    · exact (chosen (a := a) (xs := xs) h).1
  · exact both _ (by trivial) (by trivial)

theorem round (xs : Bytes) (tie : Bool) (mode : Probe.Mode) (k : Nat)
    (limit : xs.length ≤ k) : strict mode k (write xs tie) = some xs := by
  rw [strict_exact]
  exact inflate_iff.mpr ⟨limit,accepted (selected xs tie)⟩

end RCompress.Deflate.Coupled.Nibble
