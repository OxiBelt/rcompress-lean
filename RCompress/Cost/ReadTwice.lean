import RCompress.Checksum.PrefixLaw
import RCompress.Cost.PairBlind

namespace RCompress.LZ.Cuts

structure Two (α : Type) where
  first : Nat
  next : α → Nat
  result : α → α → α

variable {α : Type}

def lookup (f : Bytes → α) (h : Bytes) (i : Nat) := f (h.take i)

def Two.ask (a : Two α) (f : Bytes → α) (h : Bytes) :=
  let x := lookup f h a.first
  a.result x (lookup f h (a.next x))

def exactTwo (f : Bytes → α) := ∃ a : Two α, ∀ h : Bytes, h.length = 15 →
  a.ask f h = f (goal h)

/-- A probe in any one of these zones might see one changed prefix.
    Later positions are allowed to saturate at the complete history. -/
def zone (i : Nat) : Missing :=
  if i < 10 then .before else if i < 15 then .residual else .after

theorem hole (x y : Missing) : ∃ z, x ≠ z ∧ y ≠ z := by
  cases x <;> cases y <;> first | exact ⟨.before,by decide⟩ |
    exact ⟨.residual,by decide⟩ | exact ⟨.after,by decide⟩

def localTest [DecidableEq α] (f : Bytes → α) (h w : Bytes) (z : Missing) :=
  h.length = 15 ∧ w.length = 15 ∧ f (goal h) ≠ f (goal w) ∧
    (List.range 16).all (fun i => decide (zone i = z ∨ lookup f h i = lookup f w i)) = true

variable [DecidableEq α] {f : Bytes → α} {h w : Bytes} {z : Missing}

theorem same (ok : localTest f h w z) (i : Nat) (away : zone i ≠ z) :
    lookup f h i = lookup f w i := by
  have atCap : zone (min i 15) = zone i := by unfold zone;split <;> split <;> grind
  have e := of_decide_eq_true (List.all_eq_true.mp ok.2.2.2 (min i 15)
    (List.mem_range.mpr (by omega)))
  have eq := e.resolve_left (by rwa [atCap])
  have ah : h.take (min i 15) = h.take i := by
    rw [← ok.1,← List.take_take,List.take_length]
  have aw : w.take (min i 15) = w.take i := by
    rw [← ok.2.1,← List.take_take,List.take_length]
  simpa only [lookup,ah,aw] using eq

theorem lower (base : Bytes) (alts : Missing → Bytes)
    (ok : ∀ m, localTest f base (alts m) m) : ¬exactTwo f := by
  rintro ⟨a,correct⟩
  obtain ⟨m,l,r⟩ := hole (zone a.first) (zone (a.next (lookup f base a.first)))
  have valid := ok m
  have first := same valid _ l
  have second := same valid _ r
  apply valid.2.2.1
  rw [← correct base valid.1,← correct (alts m) valid.2.1]
  simp only [Two.ask,← first,second]

theorem upper {β : Type} {g : Bytes → β} {ops : Updates β} (law : Preserves ops g) :
    ∃ result : β → β → β → β, ∀ hist : Bytes, hist.length = 15 →
      result (lookup g hist 5) (lookup g hist 15) (lookup g hist 10) = g (goal hist) := by
  refine ⟨ops.copy 10 15,fun h len => ?_⟩
  have ok := (allowed len).2.2
  have e := law.interval ok (Nat.le_refl _)
  rw [List.take_length,periodic_length,len] at e
  have full : lookup g h 15 = g h := by rw [lookup,← len,List.take_length]
  rw [full];exact e

end RCompress.LZ.Cuts
