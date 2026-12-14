import RCompress.Cost.GuardLower

namespace RCompress.Deflate.Screen.Residual
open LZ

def encode (s : Meter) (ok : Form s) : Label := ⟨number s,(covered ok).1⟩

def value (i : Label) := representativeAt i.val

theorem ready (i : Label) : Form (value i) := (slot i.isLt).1

def base := encode start first

def jump (i : Label) (j : Fin 10) : Label :=
  encode ((value i).add (letter j)) (move (ready i) _)

def step (i : Label) (t : Token) := jump i (digit t)

def showAt (i : Label) (p : Nat) := reply (value i) p

theorem stands {s : Meter} (ok : Form s) :
    Matches (value (encode s ok)) s :=
  sound (ready _) ok (covered ok).2

theorem transition {s : Meter} (ok : Form s) (t : Token) :
    step (encode s ok) t = encode (s.add t) (move ok t) := by
  apply Fin.ext
  apply (sameIndex (move (ready (encode s ok)) (letter (digit t))) (move ok t)).mpr
  rw [reduce]
  exact shift (stands ok) [t]

theorem many {s : Meter} (ok : Form s) (ts : List Token) :
    ts.foldl step (encode s ok) = encode (consume s ts) (legal ok ts) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons,transition,ih]
    rfl

theorem answer {s : Meter} (ok : Form s) (pos : Nat) :
    showAt (encode s ok) pos = reply s pos := stands ok [] pos

def process (ts : List Token) (pos : Nat) := showAt (ts.foldl step base) pos

theorem correct (ts : List Token) (pos : Nat) : process ts pos = quick pos ts := by
  rw [process,base,many,answer,reply_eq]

theorem attain (i : Label) : (exampleFor i).foldl step base = i := by
  rw [base,many]
  exact Fin.ext (realized i)

theorem states (ts : List Token) : ts.foldl step base = encode (measure 0 ts)
    (by rw [← read];exact legal first _) := by
  rw [base,many]
  apply Fin.ext
  exact congrArg number (read ts)

end RCompress.Deflate.Screen.Residual
