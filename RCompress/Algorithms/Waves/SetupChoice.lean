import RCompress.Algorithms.Waves.ProbeTrace

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup

structure Fees where
  byte : Nat
  run : Nat
  deriving Repr, DecidableEq

/-- None denotes use of run generation at every feasible cap. -/
def threshold (f : Fees) (d n : Nat) : Option Nat :=
  if f.run = 0 then none else
    let q := n*f.byte/f.run
    if n ≤ q*d then none else some ((q+1)*d)

def grouped (cut : Option Nat) (cap : Nat) : Bool :=
  match cut with
  | none => true
  | some stop => decide (cap < stop)

def charge (f : Fees) (cap d n : Nat) (runs : Bool) :=
  if runs then (bands cap d n).length*f.run else n*f.byte

theorem test {cap d : Nat} (pos : 0 < d) (room : d ≤ cap) (f : Fees) (n : Nat) :
    grouped (threshold f d n) cap ↔ charge f cap d n true ≤ charge f cap d n false := by
  simp only [charge,ite_true,Bool.false_eq_true,ite_false,Bands.length pos room,threshold]
  split
  next free => simp [grouped,free]
  next cost =>
    have live := Nat.pos_of_ne_zero cost
    rw [← Nat.le_div_iff_mul_le live]
    let q := n*f.byte/f.run
    have full : rounds d n ≤ q ↔ n ≤ q*d := rounds_le pos
    have earlier : cap/d ≤ q ↔ cap < (q+1)*d :=
      Nat.lt_succ_iff.symm.trans (Nat.div_lt_iff_lt_mul pos)
    split
    next low =>
      exact iff_of_true rfl (Nat.le_trans (Nat.min_le_right ..) (full.mpr low))
    next high =>
      have h := mt full.mp high
      rw [grouped,decide_eq_true_eq,← earlier]
      change cap/d ≤ q ↔ min (cap/d) (rounds d n) ≤ q
      omega

theorem best {cap d : Nat} (pos : 0 < d) (room : d ≤ cap) (f : Fees) (n : Nat)
    (rival : Bool) :
    charge f cap d n (grouped (threshold f d n) cap) ≤ charge f cap d n rival := by
  have eq := test pos room f n
  cases rival <;> cases h : grouped (threshold f d n) cap <;> rw [h] at eq <;>
    simp only [Bool.false_eq_true,true_iff,false_iff] at eq <;> omega

theorem monotone (cut : Option Nat) {a b : Nat} (le : a ≤ b)
    (hit : grouped cut b) : grouped cut a := by
  cases cut with
  | none => rfl
  | some k =>
    simp only [grouped,decide_eq_true_eq] at *
    omega

end RCompress.LZ.Wave.Shortcut.Bands.Setup

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup

variable {α : Type} (push : α → Op → α)

/-- Per-byte address generation without a list, for comparison. -/
def lanes (cap d i : Nat) (s : α) : Nat → α
  | 0 => s
  | n+1 => lanes cap d (i+1) (push s (.back (offset cap d i))) n

theorem expanded (cap d i n : Nat) (s : α) :
    lanes push cap d i s n =
      ((List.range' i n).map (fun j => Op.back (offset cap d j))).foldl push s := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih => rw [lanes,List.range'_succ,List.map_cons,List.foldl_cons,ih]

structure Cached where
  token : Token
  cut : Option Nat
  deriving Repr, DecidableEq

def save (f : Fees) (t : Token) : Cached :=
  ⟨t,match t with
    | .lit _ => none
    | .copy d n => threshold f d n⟩

def issue (cap : Nat) (s : α) (cmd : Cached) : α :=
  match cmd.token with
  | .lit b => push s (.byte b)
  | .copy d n =>
    if grouped cmd.cut cap then generate (repeatOp push) cap d n s
    else lanes push cap d 0 s n

theorem equal (cap : Nat) (s : α) (cmd : Cached) :
    issue push cap s cmd = Bands.issue push cap s cmd.token := by
  rw [issue]
  cases cmd.token with
  | lit => rfl
  | copy d n =>
    change (if grouped cmd.cut cap then generate (repeatOp push) cap d n s
      else lanes push cap d 0 s n) = generate (repeatOp push) cap d n s
    split
    · rfl
    · rw [copy_eq,expanded,copy,List.range_eq_range']

theorem preserved (cap : Nat) (s : α) (cmds : List Cached) :
    cmds.foldl (issue push cap) s = (Shortcut.program cap (cmds.map Cached.token)).foldl push s := by
  rw [← fused]
  unfold feed
  induction cmds generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons,equal,ih]
    rfl

end RCompress.LZ.Wave.Shortcut.Bands.Setup

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup

/-- Independent actions per occurrence. Equal literal work is excluded. -/
inductive Paid (f : Fees) (cap : Nat) : List Token → Nat → Prop where
  | nil : Paid f cap [] 0
  | lit {b ts price} : Paid f cap ts price → Paid f cap (.lit b::ts) price
  | copy {d n ts price} (r : Bool) : Paid f cap ts price →
      Paid f cap (.copy d n::ts) (charge f cap d n r + price)

def quoted (f : Fees) (cap : Nat) (cmd : Cached) :=
  match cmd.token with
  | .lit _ => 0
  | .copy d n => charge f cap d n (grouped cmd.cut cap)

def total (f : Fees) (cap : Nat) (ts : List Token) :=
  ((ts.map (save f)).map (quoted f cap)).sum

theorem attainable (f : Fees) (cap : Nat) (ts : List Token) :
    Paid f cap ts (total f cap ts) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    rw [total,List.map_cons,List.map_cons,List.sum_cons,← total]
    cases t with
    | lit b =>
      rw [show quoted f cap (save f (.lit b)) = 0 from rfl,Nat.zero_add]
      exact .lit ih
    | copy d n => exact .copy (grouped (threshold f d n) cap) ih

theorem minimum {f : Fees} {cap cost : Nat} {ts : List Token} {p : Limits} {h out : Bytes}
    (valid : Expands p h ts out) (room : Rebase.required ts ≤ cap)
    (rival : Paid f cap ts cost) : total f cap ts ≤ cost := by
  induction rival generalizing h out with
  | nil => exact Nat.le_refl _
  | @lit b ts price _ ih =>
    obtain ⟨_,_,_,rest,_⟩ := expands_cons.mp valid
    rw [total,List.map_cons,List.map_cons,List.sum_cons,← total,
      show quoted f cap (save f (.lit b)) = 0 from rfl,Nat.zero_add]
    exact ih rest room
  | @copy d n ts price r _ ih =>
    obtain ⟨_,_,ok,rest,_⟩ := expands_cons.mp valid
    have ⟨a,b⟩ := Nat.max_le.mp room
    exact Nat.add_le_add (best ok.2.2.1 a f n r) (ih rest b)

end RCompress.LZ.Wave.Shortcut.Bands.Setup
