import RCompress.Spec.HeaderTransition

namespace RCompress.Brotli.Micro.Split
open Wire Rolling

abbrev Parse := Staged.Plan Fields
abbrev Trial := Script.Trial Staged.Val Fields

structure Delay (k : Nat) where
  start : AtCode k
  program : Parse
  bits : Bits

inductive Route (k : Nat)
  | fail
  | wait (d : Delay k)
  | active (c : Cursor k)

variable {k w j : Nat} {a : AtCode k} {h : History} {sent : Bytes}
  {f : Bytes → Option Bytes} {old bs : Bits} {t : Trial} {p : Parse}

structure Open (w : Nat) (a : AtCode k) (old : Bits) (p : Parse) (bs : Bits) : Prop where
  depth : ∃ j, Script.Safe w j p
  short : bs.length < w
  rest : ∀ more, (coding a.env.large).run (old++more) = p.sequence.run (bs++more)

def Delayed (w : Nat) (sent : Bytes) (f : Bytes → Option Bytes) (d : Delay k) :=
  ∃ h old, d.start.live sent h ∧ f = Future k (.outer (d.start.before h)) old ∧
    Open w d.start old d.program d.bits ∧ (coding d.start.env.large).run old = none

def Correct (w : Nat) (sent : Bytes) (f : Bytes → Option Bytes) : Route k → Prop
  | .fail => ∀ xs, f xs = none
  | .wait d => Delayed w sent f d
  | .active c => Sound c.node ∧ Same k sent f c.node c.suffix

def route (a : AtCode k) (t : Trial) : Route k :=
  match t.event with
  | .invalid => .fail
  | .finish (s,c) r => .active (a.body s c r)
  | .pause p bs => .wait ⟨a,p,bs⟩

theorem Delayed.eof {d : Delay k} (ok : Delayed w sent f d) : f [] = none := by
  obtain ⟨_,_,_,rfl,_,empty⟩ := ok
  rw [Future,unpack_nil,List.append_nil]
  exact noHeader empty

theorem routeOK (live : a.live sent h)
    (matchesNow : t.result = (coding a.env.large).run old)
    (all : Script.Tracks w j (fun more => (coding a.env.large).run (old++more)) t) :
    Correct w sent (Future k (.outer (a.before h)) old) (route a t) := by
  obtain ⟨event,num⟩ := t
  cases event with
  | invalid =>
    intro xs;exact noHeader (all (unpack xs))
  | pause next r =>
    obtain ⟨bound,short,remainder⟩ := all
    exact ⟨h,old,live,rfl,⟨⟨_,bound⟩,short,remainder⟩,matchesNow.symm⟩
  | finish data r =>
    obtain ⟨s,c⟩ := data
    have caps := Limit.read (show (coding a.env.large).run old = some ((s,c),r) from matchesNow.symm)
    exact ⟨⟨caps.2.2,caps.2.1⟩,⟨_,AtCode.resumed live s c r,funext fun xs =>
      withHeader live (all (unpack xs))⟩⟩

def retry (w : Nat) (d : Delay k) (xs : Bytes) :=
  route d.start (Script.scan w d.program (d.bits++unpack xs) {})

theorem retryOK {d : Delay k} (ok : Delayed w sent f d) (xs : Bytes) :
    Correct w sent (fun more => f (xs++more)) (retry w d xs) := by
  obtain ⟨h,old,live,rfl,⟨⟨depth,safe⟩,_,rest⟩,_⟩ := ok
  have zero : Script.Counts w depth 0 {} := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  obtain ⟨_,all,now⟩ :=
    Script.correct (k := depth) (a := {}) safe zero (d.bits++unpack xs)
  have eq : (fun more => Future k (.outer (d.start.before h)) old (xs++more)) =
      Future k (.outer (d.start.before h)) (old++unpack xs) := by
    funext more;rw [Future,Future,unpack_append,List.append_assoc]
  rw [retry,eq]
  apply routeOK (j := depth) live (now.trans (rest _).symm)
  have forms : (fun more => (coding d.start.env.large).run (old++unpack xs++more)) =
      fun more => d.program.sequence.run (d.bits++unpack xs++more) := by
    funext more;rw [List.append_assoc,rest,List.append_assoc]
  rwa [forms]

end RCompress.Brotli.Micro.Split
