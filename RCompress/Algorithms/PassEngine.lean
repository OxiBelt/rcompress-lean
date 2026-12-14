import RCompress.Algorithms.PassWord

namespace RCompress.Deflate.Screen.Residual.Rows
open LZ

structure Cursor where
  row : Row
  phase : Fin 8
  deriving Repr, BEq

def cursor (s : Meter) (ok : Form s) : Cursor := ⟨label s ok,⟨s.phase,ok.small⟩⟩

def tick (c : Cursor) (t : Token) : Cursor :=
  ⟨use c.row (kind t),⟨(c.phase.val+cost t)%8,Nat.mod_lt _ (by decide)⟩⟩

def finish (c : Cursor) (p : Nat) := accept (output c.row) c.phase.val p

theorem advance_eq {s : Meter} (ok : Form s) (t : Token) :
    tick (cursor s ok) t = cursor (s.add t) (move ok t) := by
  rw [tick,cursor,use_eq]
  dsimp only
  rw [advance];rfl

theorem last_eq {s : Meter} (ok : Form s) (p : Nat) :
    finish (cursor s ok) p = reply s p := by
  rw [finish,cursor,output_eq,final,spectrum]

def scan : Nat → Cursor → List Token → Option Cursor
  | _,c,[] => some c
  | 0,_,_::_ => none
  | k+1,c,t::ts => scan k (tick c t) ts

theorem scan_eq (k : Nat) (ts : List Token) {s : Meter} (ok : Form s) :
    scan k (cursor s ok) ts =
      if ts.length ≤ k then some (cursor (consume s ts) (legal ok ts)) else none := by
  induction ts generalizing s k with
  | nil => cases k <;> simp [scan,consume]
  | cons t ts ih =>
    cases k with
    | zero => simp [scan]
    | succ k =>
      rw [scan,advance_eq,ih,List.length_cons]
      simp only [Nat.succ_le_succ_iff];rfl

def lookup (ts : List Token) (pos : Nat) :=
  match scan 12 (cursor start first) ts with
  | none => false
  | some c => finish c pos

theorem same (ts : List Token) (pos : Nat) : lookup ts pos = quick pos ts := by
  rw [lookup,scan_eq]
  by_cases short : ts.length ≤ 12
  · rw [ite_eq_left short]
    exact (last_eq (legal first ts) pos).trans (reply_eq ts pos)
  · have miss : (ts.drop 12).isEmpty = false := by simpa using short
    rw [ite_eq_right short,quick_eq,probe,miss];rfl

def writer (xs : Bytes) (ts : List Token) :=
  if lookup ts 0 then Training.fallback xs ts else Training.pick xs ts

theorem identical {xs h : Bytes} {ts : List Token} (ok : Expands limits h ts xs) :
    writer xs ts = Training.pick xs ts := by
  rw [writer,same];exact Screen.selected ok

end RCompress.Deflate.Screen.Residual.Rows
