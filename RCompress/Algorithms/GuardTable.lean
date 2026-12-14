import RCompress.Algorithms.GuardMaskBits

namespace RCompress.Deflate.Screen.Residual
open LZ

def links : Vector (Vector Label 10) size := Vector.ofFn fun i => Vector.ofFn (jump i)
def outputs : Vector UInt8 size := Vector.ofFn maskByte

def follow (i : Label) (t : Token) := links[i.val][(digit t).val]
def ask (i : Label) (pos : Nat) := get outputs[i.val] pos

theorem follow_eq : follow = step := by
  funext i t
  simp [follow,links,step]

theorem ask_eq : ask = showAt := by
  funext i p
  simp [ask,outputs,readMask]

def loop (go : Label → Token → Label) : Nat → Label → List Token → Option Label
  | _,i,[] => some i
  | 0,_,_::_ => none
  | k+1,i,t::ts => loop go k (go i t) ts

theorem loop_eq (go : Label → Token → Label) (k : Nat) (i : Label) (ts : List Token) :
    loop go k i ts = if ts.length ≤ k then some (ts.foldl go i) else none := by
  induction ts generalizing k i with
  | nil => cases k <;> simp [loop]
  | cons t ts ih =>
    cases k with
    | zero => simp [loop]
    | succ k => rw [loop,ih];simp

def run (go : Label → Token → Label) (finish : Label → Nat → Bool)
    (ts : List Token) (pos : Nat) :=
  match loop go 12 base ts with
  | none => false
  | some i => finish i pos

theorem run_eq {go : Label → Token → Label} {finish : Label → Nat → Bool}
    (link : go = step) (lookup : finish = showAt) (ts : List Token) (pos : Nat) :
    run go finish ts pos = quick pos ts := by
  rw [run,link,lookup,loop_eq]
  by_cases small : ts.length ≤ 12
  · rw [ite_eq_left small];exact correct ts pos
  · rw [ite_eq_right small,quick_eq,probe]
    have miss : (ts.drop 12).isEmpty = false := by simpa using small
    rw [miss];rfl

def table (ts : List Token) (pos : Nat) := run follow ask ts pos

theorem table_eq (ts : List Token) (pos : Nat) : table ts pos = quick pos ts :=
  run_eq follow_eq ask_eq ts pos

theorem logicalBytes : (size * (10*10+8)+7)/8 = 10071 := by decide +kernel

end RCompress.Deflate.Screen.Residual
