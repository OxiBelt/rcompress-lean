import RCompress.Cost.RetryCost

namespace RCompress.Brotli.Micro.Split
open Wire

def calls (t : Trial) := t.stats.successes+t.stats.misses

variable {w j k : Nat} {p : Parse} {bs : Bits} {t : Trial} {x : Fields}
  {r : Bits} {a : AtCode k} {out : LZ.Buffer}

theorem noMiss (p : Parse) (bs : Bits) (stats : Script.Stats)
    (hit : (Script.scan w p bs stats).event = .finish x r) :
    (Script.scan w p bs stats).stats.misses = stats.misses := by
  induction p generalizing stats bs with
  | done => rfl
  | bad => contradiction
  | need g next ih =>
    rw [Script.scan] at hit ⊢
    split at hit
    next eq => dsimp only at hit;split at hit <;> contradiction
    next v tail eq =>
      exact ih v tail stats.hit hit

def Chargeable (w j : Nat) (t : Trial) :=
  t.stats.successes ≤ j ∧ t.stats.misses ≤ 1 ∧
    (∀ x r, t.event = .finish x r → t.stats.misses = 0) ∧
    (∀ s r, t.event = .pause s r → Script.Safe w (j-t.stats.successes) s)

theorem chargeable (safe : Script.Safe w j p) (bs : Bits) :
    Chargeable w j (Script.scan w p bs {}) := by
  have zero : Script.Counts w j 0 {} := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  obtain ⟨n,yes,_⟩ := Script.correct (a := {}) (k := j) safe zero bs
  refine ⟨n.success,n.failure,fun _ _ found => noMiss _ _ _ found,fun s r found => ?_⟩
  rw [Script.Tracks,found] at yes;exact yes.1

def Reserve (w j : Nat) : Option (Client k) → Prop
  | some ⟨_,.staged d⟩ => Script.Safe w j d.program
  | _ => True

def fee : Option (Client k) → Nat
  | some ⟨_,.plain _⟩ => 0
  | _ => 1

structure Bill where
  calls : Nat := 0
  allowance : Nat := 0

def Covers (w j : Nat) (b : Bill) (client : Option (Client k)) :=
  ∃ left, Reserve w left client ∧ b.calls+left ≤ j+b.allowance+fee client

def bill (w : Nat) (c : Cursor k) : Bill :=
  match c.node with
  | .outer (.payload e _ _ (.coded _)) =>
    let amount := (Staged.Choices.select e.large w).bill.total
    ⟨calls (Script.scan w (Staged.Choices.adaptive e.large w) c.suffix {}),amount⟩
  | _ => {}

theorem granted (ok : Chargeable w j t) (a : AtCode k) (out : LZ.Buffer) :
    Covers w 0 ⟨calls t,j⟩
      (match t.event with
      | .pause s r => some ⟨out,.staged ⟨a,s,r⟩⟩
      | _ => none) := by
  obtain ⟨hit,miss,_,later⟩ := ok
  split
  next s r eq =>
    exact ⟨_,later s r eq,by simp only [fee,calls];omega⟩
  next => exact ⟨0,trivial,by simp only [fee,calls];omega⟩

theorem allocated (room : 24 ≤ w) (c : Cursor k) (out : LZ.Buffer) :
    Covers w 0 (bill w c) ((convert w c).bind fun m => pure ⟨out,m⟩) := by
  rw [bill];split
  next e b last n eq =>
    let a : AtCode k := ⟨e,b,last,n,eq ▸ c.valid⟩
    have first := granted (chargeable (Staged.Choices.model e.large room).safe c.suffix) a out
    rw [convert];split
    next h =>
      rw [eq] at h;cases h
      rw [lower]
      change Covers _ _ _ ((match (Script.scan w (Staged.Choices.adaptive e.large w) c.suffix {}).event with
        | .pause p r => some (Mode.staged ⟨a,p,r⟩)
        | _ => none).bind _)
      cases status : (Script.scan w (Staged.Choices.adaptive e.large w) c.suffix {}).event <;>
        rw [status] at first <;> exact first
    next no => exact (no _ _ _ _ eq).elim
  next off =>
    rw [convert];split
    next yes => exact (off _ _ _ _ yes).elim
    next => exact ⟨0,trivial,Nat.zero_le _⟩

end RCompress.Brotli.Micro.Split
