import RCompress.Cost.InstructionLimit
import RCompress.Cost.PeakDelay
import RCompress.Cost.OuterBits
import RCompress.Pipeline.MicroInterface

namespace RCompress.Brotli.Limit
open Wire Resume

def Sized : Stage → Prop
  | .body _ _ _ c cats _ => Table c ∧ Caps cats
  | _ => True

def Attended (bs : Bits) : Stage → Prop
  | .body _ _ _ c cats n => Missing c cats n bs
  | _ => True

def maxPending : Stage → Nat
  | .start _ _ ext => if ext then 14 else 7
  | .head .. => 31
  | .payload e _ _ (.coded _) => ceiling e.large
  | .body _ _ _ c _ k => if k = 0 then 0 else fullCommand c.params
  | .done _ => 8
  | _ => 1

def Clear (xs : Bits) : Stage → Prop
  | .payload _ _ _ .done => True
  | .payload _ _ _ (.raw _) | .payload _ _ _ (.metadata _) => xs = []
  | _ => True

variable {out : Bytes} {k pos : Nat} {s t : Stage} {bs extra : Bits} {xs : Bytes}

theorem progressed (safe : Sized s) (step : Step pos s t bs) : Sized t := by
  cases step with
  | init | head => trivial
  | empty | raw | skip | close => unfold after;split <;> trivial
  | codes read =>
    have ok := Limit.read (Grammar.run_append _ read [])
    exact ⟨ok.2.2,ok.2.1⟩
  | issue _ cmd _ _ _ =>
    exact ⟨safe.1,(planRead safe.1 safe.2 (Grammar.run_append _ cmd [])).1⟩

theorem awaited (calm : Settled k ⟨s,bs⟩) (none : ∀ h, s ≠ .done h)
    (hit : (pump k s (bs++unpack xs)).finish = some out) :
    ∃ t a r, Step (8-bs.length%8) s t a ∧ bs++unpack xs = a++r ∧ bs.length < a.length := by
  have bad : Cursor.finish ⟨s,bs++unpack xs⟩ = Option.none := by
    cases s <;> first | rfl | exact False.elim (none _ rfl)
  cases got : Resume.read s (bs++unpack xs) with
  | none => rw [pump_none got,bad] at hit;contradiction
  | some pair =>
    obtain ⟨u,r⟩ := pair
    rw [pump_step got] at hit;split at hit
    next gate =>
      have align : (8-bs.length%8+(bs++unpack xs).length)%8 = 0 := by
        rw [List.length_append,unpack_length];omega
      obtain ⟨a,step,eq⟩ := (read_iff align).mp got
      refine ⟨u,a,r,step,eq,?_⟩
      apply Nat.lt_of_not_ge
      intro short
      have front := congrArg (List.take a.length) eq
      rw [List.take_append_of_le_length short,List.take_left] at front
      have split := List.take_append_drop a.length bs
      rw [front] at split
      obtain ⟨same,empty⟩ := calm _ _ _ step split.symm gate.1
      change s = u at same;subst u;subst a
      rw [List.nil_append] at eq
      have := moves_iff.mp gate.2
      rw [eq] at this;omega
    next => rw [bad] at hit;contradiction

theorem waiting (ordinary : Sized s) (control : Attended bs s) (empty : Clear bs s)
    (calm : Settled k ⟨s,bs⟩) (ok : (pump k s (bs++unpack xs)).finish = some out) :
    bs.length < maxPending s := by
  by_cases done : ∃ h, s = Stage.done h
  · obtain ⟨h,rfl⟩ := done
    rw [pump_none (by rfl : Resume.read (.done h) (bs++unpack xs) = Option.none)] at ok
    rw [Cursor.finish] at ok
    dsimp only at ok
    split at ok
    next yes =>
      have := yes.1
      rw [List.length_append] at this
      rw [maxPending];omega
    next => contradiction
  obtain ⟨_,_,r,step,eq,late⟩ := awaited calm (by simpa using done) ok
  cases step with
  | init w => exact Nat.lt_of_lt_of_le late (opening _ _ _ w)
  | head hd => exact Nat.lt_of_lt_of_le late (outer _ _ hd)
  | raw | skip =>
    change bs = [] at empty
    rw [empty];exact Nat.zero_lt_succ _
  | codes books => exact Nat.lt_of_lt_of_le late (safe _ _ _ books)
  | empty | close => contradiction
  | @issue e h last c s n op a next good cmd sized act cap =>
    have hit := Grammar.run_append _ cmd r
    rw [← eq] at hit
    have len := congrArg List.length eq
    rw [List.length_append,List.length_append] at len
    rw [maxPending,ite_eq_right (Nat.ne_of_gt good)]
    exact blocked ordinary.1 ordinary.2 control hit (by omega)

end RCompress.Brotli.Limit
