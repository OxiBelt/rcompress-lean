import RCompress.Algorithms.Waves.SetupChoice

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup

/-- Fixed byte-path charge and number of variable-price run callbacks.
    Literal processing and all other shared work cancel. -/
structure Job where
  fixed : Nat
  calls : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

def jobs (amount cap : Nat) : List Token → List Job
  | [] => []
  | .lit _::ts => jobs amount cap ts
  | .copy d n::ts => ⟨n*amount,Rebase.Folded.pieces cap (.copy d n)⟩ :: jobs amount cap ts

def fee (j : Job) (rate : Nat) (r : Bool) := if r then j.calls*rate else j.fixed
def ideal (j : Job) (rate : Nat) := min j.fixed (j.calls*rate)

def optimum (js : List Job) (rate : Nat) := (js.map (ideal · rate)).sum

def cost (js : List Job) (rate : Nat) (flags : List Bool) :=
  ((js.zip flags).map (fun p => fee p.1 rate p.2)).sum

def loss (js : List Job) (rate : Nat) (flags : List Bool) :=
  cost js rate flags - optimum js rate

variable {rate lo hi : Nat} {js : List Job} {flags : List Bool}

theorem cost_cons (j : Job) (js : List Job) (rate : Nat) (r : Bool) (fs : List Bool) :
    cost (j::js) rate (r::fs) = fee j rate r + cost js rate fs := rfl

theorem opt_cons (j : Job) (js : List Job) (rate : Nat) :
    optimum (j::js) rate = ideal j rate + optimum js rate := rfl

theorem below (j : Job) (rate : Nat) (r : Bool) : ideal j rate ≤ fee j rate r := by
  cases r <;> simp [ideal,fee] <;> omega

theorem cheapest (ok : flags.length = js.length) (rate : Nat) :
    optimum js rate ≤ cost js rate flags := by
  induction js generalizing flags with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    cases flags with
    | nil => contradiction
    | cons r rs => exact Nat.add_le_add (below j rate r) (ih (Nat.succ.inj ok))

def adapt (js : List Job) (rate : Nat) :=
  js.map fun j => decide (j.calls*rate ≤ j.fixed)

theorem optimal (js : List Job) (rate : Nat) : (adapt js rate).length = js.length ∧
    cost js rate (adapt js rate) = optimum js rate := by
  refine ⟨by simp [adapt],?_⟩
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [adapt,List.map_cons,← adapt,cost_cons,opt_cons,ih,ideal,fee]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem loss_cons (j : Job) (rate : Nat) (r : Bool) (ok : flags.length = js.length) :
    loss (j::js) rate (r::flags) = (fee j rate r - ideal j rate) + loss js rate flags := by
  have := cheapest ok rate
  have here := below j rate r
  rw [loss,cost_cons,opt_cons,loss];omega

end RCompress.LZ.Wave.Shortcut.Bands.Setup

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup

variable {lo rate hi : Nat} {js : List Job} {flags : List Bool}

def slope (js : List Job) (flags : List Bool) :=
  ((js.zip flags).map fun p => if p.2 then p.1.calls else 0).sum

theorem affine (js : List Job) (flags : List Bool) (rate more : Nat) :
    cost js (rate+more) flags = cost js rate flags + slope js flags * more := by
  induction js generalizing flags with
  | nil => simp [cost,slope]
  | cons j js ih =>
    cases flags with
    | nil => simp [cost,slope]
    | cons r fs =>
      have step : slope (j::js) (r::fs) = (if r then j.calls else 0) + slope js fs := rfl
      rw [cost_cons,cost_cons,ih,step,Nat.add_mul]
      cases r <;> simp [fee,Nat.mul_add] <;> omega

def worst (js : List Job) (lo hi : Nat) (flags : List Bool) :=
  max (loss js lo flags) (loss js hi flags)

theorem atMost (_ok : flags.length = js.length) (l : lo ≤ rate) (u : rate ≤ hi) :
    loss js rate flags ≤ worst js lo hi flags := by
  let rival := adapt js rate
  have valid : rival.length = js.length := (optimal js rate).1
  have champion : cost js rate rival = optimum js rate := (optimal js rate).2
  rw [worst,loss,← champion]
  by_cases faster : slope js flags ≤ slope js rival
  · apply Nat.le_trans _ (Nat.le_max_left ..)
    have one := affine js flags lo (rate-lo)
    have two := affine js rival lo (rate-lo)
    rw [Nat.add_sub_cancel' l] at one two
    have lt := Nat.mul_le_mul_right (rate-lo) faster
    have other := cheapest valid lo
    unfold loss;omega
  · apply Nat.le_trans _ (Nat.le_max_right ..)
    have one := affine js flags rate (hi-rate)
    have two := affine js rival rate (hi-rate)
    rw [Nat.add_sub_cancel' u] at one two
    have lt := Nat.mul_le_mul_right (hi-rate) (Nat.le_of_not_ge faster)
    have other := cheapest valid hi
    unfold loss;omega

theorem exact {bound : Nat} (ok : flags.length = js.length) (le : lo ≤ hi) :
    worst js lo hi flags ≤ bound ↔
      ∀ rate, lo ≤ rate → rate ≤ hi → loss js rate flags ≤ bound := by
  constructor
  · exact fun top _ l u => Nat.le_trans (atMost ok l u) top
  · exact fun all => Nat.max_le.mpr ⟨all _ (Nat.le_refl _) le,all _ le (Nat.le_refl _)⟩

end RCompress.LZ.Wave.Shortcut.Bands.Setup

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup

def bind : List Token → List Bool → List Cached
  | [], _ => []
  | .lit b::ts, fs => ⟨.lit b,none⟩ :: bind ts fs
  | .copy d n::ts, r::fs =>
    ⟨.copy d n,if r then none else some 0⟩ :: bind ts fs
  | .copy d n::ts, [] => ⟨.copy d n,none⟩ :: bind ts []

theorem spelling (ts : List Token) (flags : List Bool) :
    (bind ts flags).map Cached.token = ts := by
  induction ts generalizing flags with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> cases flags <;> rw [bind,List.map_cons,ih] <;> rfl

theorem implementation {α : Type} (push : α → Op → α) (s : α) (cap : Nat)
    (ts : List Token) (flags : List Bool) :
    (bind ts flags).foldl (issue push cap) s =
      (Shortcut.program cap ts).foldl push s := by
  rw [preserved,spelling]

variable {p : Limits} {h out : Bytes} {ts : List Token} {flags : List Bool} {cap amount : Nat}

theorem pricing (valid : Expands p h ts out) (room : Rebase.required ts ≤ cap)
    (fit : flags.length = (jobs amount cap ts).length) (rate : Nat) :
    ((bind ts flags).map (quoted ⟨amount,rate⟩ cap)).sum =
      cost (jobs amount cap ts) rate flags := by
  induction valid generalizing flags with
  | nil => rfl
  | @cons h t ts a b first rest ih =>
    cases t with
    | lit b =>
      rw [bind,List.map_cons,List.sum_cons,ih room fit,jobs]
      exact Nat.zero_add _
    | copy d n =>
      rw [jobs] at fit
      cases flags with
      | nil => contradiction
      | cons r fs =>
        have ⟨enough,next⟩ := Nat.max_le.mp room
        rw [bind,List.map_cons,List.sum_cons,ih next (Nat.succ.inj fit),jobs,cost_cons]
        have eq := Rebase.Folded.number (n := n) first.2.2.1 enough
        rw [eq]
        have count := Bands.length first.2.2.1 enough n
        cases r <;> simp [quoted,charge,grouped,fee,count]

theorem gap :
    let j := Job.mk 3 1
    worst [j,j] 1 5 [true,true] = 4 ∧ worst [j,j] 1 5 [false,false] = 4 ∧
      worst [j,j] 1 5 [true,false] = 2 := by decide +kernel

end RCompress.LZ.Wave.Shortcut.Bands.Setup
