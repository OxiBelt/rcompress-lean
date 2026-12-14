import RCompress.Algorithms.KnownSlots

namespace RCompress.Deflate.Screen.Residual.Known
open LZ

def encodeAt (p : Nat) (s : Meter) (ok : Form s) : Idx :=
  ⟨numberAt s p,labelBound ok p⟩

def initial (p : Nat) := encodeAt p start first

theorem stable {s t : Meter} {p : Nat} (agree : Same p s t) (token : Token) :
    Same p (s.add token) (t.add token) := fun ts => agree (token::ts)

theorem equiv (p : Nat) {s : Meter} (ok : Form s) :
    Same p (rep p (encodeAt p s ok)) s :=
  (exactPhase (rep_ok p _).1 ok).mpr (rep_ok p _).2

def jump (p : Nat) (i : Idx) (j : Fin 10) :=
  encodeAt p ((rep p i).add (letter j)) (move (rep_ok p i).1 _)

def output (p : Nat) (i : Idx) := reply (rep p i) p

structure Table where
  base : Idx
  rows : Vector (Vector Idx 10) width
  answer : Vector Bool width

def build (p : Nat) : Table :=
  ⟨initial p,Vector.ofFn (fun i => Vector.ofFn (jump p i)),Vector.ofFn (output p)⟩

def Table.tick (q : Table) (i : Idx) (x : Token) := q.rows[i.val][(digit x).val]

theorem tick (p : Nat) {s : Meter} (ok : Form s) (x : Token) :
    (build p).tick (encodeAt p s ok) x = encodeAt p (s.add x) (move ok x) := by
  simp only [Table.tick,build,Vector.getElem_ofFn]
  apply Fin.ext
  apply (exactPhase (p := p)
    (move (rep_ok p (encodeAt p s ok)).1 (letter (digit x))) (move ok x)).mp
  rw [reduce]
  exact stable (equiv p ok) x

def Table.feed (q : Table) : Nat → Idx → List Token → Option Idx
  | _,i,[] => some i
  | 0,_,_::_ => none
  | k+1,i,t::ts => q.feed k (q.tick i t) ts

theorem flow (p k : Nat) {s : Meter} (ok : Form s) (ts : List Token) :
    (build p).feed k (encodeAt p s ok) ts =
      if ts.length ≤ k then some (encodeAt p (consume s ts) (legal ok ts)) else none := by
  induction ts generalizing k s with
  | nil => cases k <;> simp [Table.feed,consume]
  | cons t ts ih =>
    cases k with
    | zero => simp [Table.feed]
    | succ k =>
      rw [Table.feed,tick,ih]
      simp only [List.length_cons,Nat.succ_le_succ_iff];rfl

def Table.ask (q : Table) (ts : List Token) :=
  match q.feed 12 q.base ts with
  | none => false
  | some i => q.answer[i.val]

theorem final (p : Nat) (ts : List Token) : (build p).ask ts = quick p ts := by
  have one : (build p).base = encodeAt p start first := rfl
  rw [Table.ask,one,flow]
  by_cases short : ts.length ≤ 12
  · rw [ite_eq_left short]
    simp only [build,Vector.getElem_ofFn]
    exact (equiv p (legal first ts) []).trans (reply_eq ts p)
  · have miss : (ts.drop 12).isEmpty = false := by simpa using short
    rw [ite_eq_right short,quick_eq,probe,miss];rfl

theorem sizes : width * 10 = 6090 ∧ (width*(10*10+1)+7)/8 = 7689 := by decide

end RCompress.Deflate.Screen.Residual.Known
