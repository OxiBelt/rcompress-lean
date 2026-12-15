import RCompress.Algorithms.Waves.PeriodJump
import RCompress.Algorithms.Waves.ModeScan
import RCompress.Algorithms.Waves.RebaseFamily

namespace RCompress.LZ.Wave.Direct.Period

/-- One transfer per original token. The partial last issue is
    retained across calls, including across token packet cuts. -/
def token (w cap : Nat) (a : Carry) : Token → Carry
  | .lit _ => offer a w
  | .copy d n => transfer w cap d n a

def fold (w cap : Nat) (a : Carry) (ts : List Token) :=
  ts.foldl (token w cap) a

def cost (w cap : Nat) (ts : List Token) := (fold w cap (start w) ts).issued

variable {w cap n d : Nat} {a : Carry} {p : Limits} {t : Token}
    {ts : List Token} {h out : Bytes}

theorem moved (ok : Step p h t out) (wide : 0 < w) (live : 0 < a.used) (cap : Nat) :
    token w cap a t = scan w a (Shortcut.spell cap t) := by
  cases t with
  | lit => rfl
  | copy => exact transfer_eq _ _ wide ok.2.2.1 live

theorem folded (valid : Expands p h ts out) (wide : 0 < w)
    (live : 0 < a.used) (room : a.used ≤ w) (cap : Nat) :
    fold w cap a ts = scan w a (Shortcut.program cap ts) := by
  induction valid generalizing a with
  | nil => rfl
  | @cons hist t ts u v first later ih =>
    have act := Direct.live (Shortcut.step cap first) wide
    obtain ⟨one,two⟩ := bounded act a live room
    rw [fold,List.foldl_cons,← fold,moved first wide live,ih one two]
    exact (Direct.append ..).symm

theorem packets (w cap : Nat) (a : Carry) (xs : List (List Token)) :
    xs.foldl (fold w cap) a = fold w cap a xs.flatten := by
  rw [fold,List.foldl_flatten]
  rfl

theorem result (valid : Expands p h ts out) (wide : 0 < w) (cap : Nat) :
    cost w cap ts = count w (Shortcut.program cap ts) := by
  rw [cost,folded valid wide wide (Nat.le_refl _),count]

theorem more (valid : Expands p h ts out) (wide : 0 < w)
    (live : 0 < a.used) (room : a.used ≤ w) (cap : Nat) :
    0 < (fold w cap a ts).used ∧ (fold w cap a ts).used ≤ w := by
  rw [folded valid wide live room]
  exact bounded (Direct.live (Shortcut.accurate cap valid) wide) a live room

end RCompress.LZ.Wave.Direct.Period

namespace RCompress.LZ.Wave.Direct.Period

variable {w cap : Nat} {a b : Carry} {p : Limits} {ts : List Token} {h out : Bytes}

theorem continuation (valid : Expands p h ts out) (wide : 0 < w)
    (p1 : 0 < a.used) (p2 : a.used ≤ w) (q1 : 0 < b.used) (q2 : b.used ≤ w)
    (le : Better a b) (cap : Nat) : Better (fold w cap a ts) (fold w cap b ts) := by
  rw [folded valid wide p1 p2,folded valid wide q1 q2]
  exact le.scan ..

theorem no_more (valid : Expands p h ts out) (wide : 0 < w) (cap : Nat) :
    cost w cap ts ≤ out.length := by
  rw [result valid wide]
  have ok := optimal (Direct.live (Shortcut.accurate cap valid) wide)
  rw [← ok.2.1,Wave.size (Shortcut.accurate cap valid)]
  exact ok.1.count.2

theorem unmodified (ts : List Token) : Shortcut.program 0 ts = Wave.program ts := by
  have same (t : Token) : Shortcut.spell 0 t = Wave.spell t := by
    cases t with
    | lit => rfl
    | copy d n =>
      simp only [Shortcut.spell,Wave.spell,Shortcut.copy,Shortcut.offset,Shortcut.periods,
        Nat.zero_div,Nat.zero_sub,Nat.zero_min,Nat.zero_add,Nat.one_mul,
        List.map_const',List.length_range]
  simp only [Shortcut.program,Wave.program,funext same]

theorem raw (valid : Expands p h ts out) (wide : 0 < w) :
    cost w 0 ts = count w (Wave.program ts) := by rw [result valid wide,unmodified]

end RCompress.LZ.Wave.Direct.Period
