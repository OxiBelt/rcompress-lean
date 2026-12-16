import RCompress.Formats.Zstd.Templates.Schedule.RouteCredit

namespace RCompress.Zstd.Templates.Schedule
open Huffman

structure Ticket where
  saved : Nat := 0
  marks : List Mark := []
  deriving Repr, BEq, DecidableEq, Inhabited

def Ticket.sound (t : Ticket) (s : State) (js : List Job) :=
  ∃ n, Route s js t.marks n ∧ n + t.saved ≤ baseline js

def prefer (p q : Ticket) := if p.saved < q.saved then q else p

theorem selected (p q : Ticket) : (prefer p q).saved = max p.saved q.saved := by
  unfold prefer;split <;> omega

theorem selectSound {p q : Ticket} {s : State} {js : List Job}
    (a : p.sound s js) (b : q.sound s js) : (prefer p q).sound s js := by
  unfold prefer;split <;> assumption

structure Profile where
  common : Ticket
  slot : Origin → Ticket

def Profile.best (f : Profile) : State → Ticket
  | none => f.common
  | some a => prefer f.common (f.slot a)

def Profile.Bounds (f : Profile) (js : List Job) :=
  ∀ s ms n, Route s js ms n → baseline js ≤ n+(f.best s).saved

structure Exact (f : Profile) (js : List Job) : Prop where
  common : ∀ s, f.common.sound s js
  slot : ∀ a, (f.slot a).sound (some a) js
  lower : f.Bounds js

variable {f : Profile} {js : List Job}

theorem Exact.sound (h : Exact f js) (s : State) : (f.best s).sound s js := by
  cases s with
  | none => exact h.common _
  | some a => exact selectSound (h.common _) (h.slot a)

theorem fallback (f : Profile) (s : State) : f.common.saved ≤ (f.best s).saved := by
  cases s with
  | none => exact Nat.le_refl _
  | some a => rw [Profile.best,selected];omega

theorem range (h : Exact f js) (s : State) :
    (f.best s).saved ≤ f.common.saved+credit s := by
  obtain ⟨n,path,cap⟩ := h.sound s
  obtain ⟨k,p,limit⟩ := move path none
  have lo : baseline js ≤ k+f.common.saved := h.lower _ _ _ p
  omega

theorem compact (h : Exact f js) (a : Origin) :
    (f.best (some a)).saved - f.common.saved ≤ 14 := by
  have bound := range h (some a)
  have le : credit (some a) ≤ 14 := (Reduction.runs (Reduction.group a)).2.2.1
  omega

end RCompress.Zstd.Templates.Schedule
