import RCompress.Formats.Deflate.Modes

namespace RCompress.Deflate.Live
open Wire LZ RCompress.Deflate.Dynamic

structure Control where
  mode : Mode
  phase : Nat

def atBit (pos : Nat) (s : Mode) : Control := ⟨s,pos%8⟩

def move (pos n : Nat) (a : Action Mode Token) : Action Control Token :=
  ⟨atBit (pos+n) a.next,a.emit⟩

def read (rule : Rule) (s : Control) (bs : Bits) : Option (Action Control Token × Bits) := do
  let (a,rest) ← step rule s.phase s.mode bs
  return (move s.phase (bs.length-rest.length) a,rest)

def Event (rule : Rule) (s : Control) (a : Action Control Token) (front : Bits) :=
  ∃ u, Takes rule s.phase s.mode u front ∧ a = move s.phase front.length u

def parser (rule : Rule) : Machine Control Token where
  done s := endFlag s.mode
  read := read rule
  takes := Event rule
  bound s := bound s.phase s.mode
  exact := by
    intro s bs a rest
    constructor
    · intro hit
      obtain ⟨⟨u,t⟩,got,eq⟩ := Option.bind_eq_some_iff.mp hit
      cases eq
      obtain ⟨front,valid,rfl⟩ := (step_exact ..).mp got
      exact ⟨_,⟨u,valid,by simp⟩,rfl⟩
    · rintro ⟨front,⟨u,ok,rfl⟩,rfl⟩
      have readU := (step_exact rule s.phase s.mode (front++rest) u rest).mpr ⟨front,ok,rfl⟩
      simp [read,readU]
  sized := by
    rintro s a front ⟨u,valid,_⟩
    exact step_bound valid

theorem fits_parser (rule : Rule) : (parser rule).Fits := by
  intro s
  change bound s.phase s.mode ≤ 57
  cases s.mode with
  | codes _ c => exact Nat.le_trans c.fits (by decide)
  | _ => simp [bound,padding] <;> omega

def initial : Machine.Cursor Control := ⟨atBit 0 .entry,[]⟩

theorem ready_parser (rule : Rule) : (parser rule).Ready initial :=
  Machine.start rfl (by change 0 < 35+padding (0%8+3);omega)

def Path (rule : Rule) (pos : Nat) (s : Mode) (bs : Bits) (ts : List Token) :=
  (parser rule).Trace (atBit pos s) bs ts

variable {rule : Rule} {pos : Nat} {s : Mode} {u : Action Mode Token}
  {bs front tail : Bits} {ts ys : List Token}

theorem place (pos n : Nat) (s : Mode) : atBit (pos%8+n) s = atBit (pos+n) s := by
  have eq : (pos%8+n)%8 = (pos+n)%8 := by omega
  simp only [atBit,eq]

theorem Path.push (step : Takes rule (pos%8) s u front)
    (rest : Path rule (pos+front.length) u.next tail ys) :
    Path rule pos s (front++tail) (u.emit.toList++ys) := by
  refine Machine.Trace.push (m := parser rule) (a := move (pos%8) front.length u)
    ⟨_,step,rfl⟩ ?_
  change (parser rule).Trace (atBit (pos%8+front.length) u.next) _ _
  rw [place];exact rest

theorem Path.inv (h : Path rule pos s bs ts) (open_ : endFlag s = false) :
    ∃ u front tail ys, Takes rule (pos%8) s u front ∧
      Path rule (pos+front.length) u.next tail ys ∧ bs = front++tail ∧ ts = u.emit.toList++ys := by
  cases h with
  | stop closed =>
    change endFlag s = true at closed;rw [open_] at closed;contradiction
  | @push _ a head rem out hit rest =>
    obtain ⟨w,ok,rfl⟩ := hit
    refine ⟨w,head,rem,out,ok,?_,rfl,rfl⟩
    change (parser rule).Trace (atBit (pos%8+head.length) w.next) _ _ at rest
    rw [place] at rest;exact rest

theorem ended : Path rule pos .endOfStream bs ts ↔ bs = [] ∧ ts = [] := by
  constructor
  · intro h
    cases h with
    | stop => exact ⟨rfl,rfl⟩
    | push hit =>
      obtain ⟨a,ok,_⟩ := hit
      exact False.elim ok
  · rintro ⟨rfl,rfl⟩;exact .stop rfl

end RCompress.Deflate.Live
