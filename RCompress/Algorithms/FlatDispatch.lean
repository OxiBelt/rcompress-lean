import RCompress.Cost.UniformOptimum
import RCompress.Formats.Brotli.FactorWriter

namespace RCompress.Brotli.Run.FlatCost
open PrefixCode Wire Collapse
open Deflate.Describe (span span_stop span_replicate)

def check (ws : List Nat) (d : Nat) : Bool :=
  if 0 < d ∧ d ≤ 15 then span d ws == 2^d && (ws.drop (2^d)).all (· == 0)
  else false

def detect (ws : List Nat) : Option Nat :=
  let d := ws.headD 0
  if check ws d then some d else none

def dispatch (limit : Nat) (ws : List Nat) :=
  match detect ws with
  | some d => some (header limit d)
  | none => Aux.Factor.header limit ws

variable {d limit : Nat} {ws : List Nat}

theorem checked : check ws d = true ↔
    0 < d ∧ d ≤ 15 ∧ 2^d ≤ ws.length ∧ ws = Aux.paddedTo ws.length (flat d) := by
  unfold check
  split
  next bounds =>
    rw [Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨length,tail⟩
      have eq := (Deflate.Describe.after d ws).1
      rw [length] at eq
      have size := congrArg List.length eq
      rw [List.length_append,List.length_replicate] at size
      refine ⟨bounds.1,bounds.2,by omega,?_⟩
      have zeros := List.eq_replicate_of_mem (a := 0) (l := ws.drop (2^d))
        (fun i m => beq_iff_eq.mp (List.all_eq_true.mp tail i m))
      rw [List.length_drop] at zeros
      rw [Aux.paddedTo,flat,List.length_replicate,← zeros];exact eq
    · rintro ⟨pos,_,_,eq⟩
      generalize ws.length = n at eq
      subst ws
      unfold Aux.paddedTo flat
      have endRule : (List.replicate (n-(List.replicate (2^d) d).length) 0).head? ≠ some d := by
        cases n-(List.replicate (2^d) d).length with
        | zero => simp
        | succ m => simp [List.replicate_succ,Nat.ne_of_lt pos]
      rw [span_replicate,span_stop endRule,Nat.add_zero]
      refine ⟨rfl,?_⟩
      rw [List.drop_append_of_le_length (by simp : 2^d ≤ (List.replicate (2^d) d).length)]
      simp
  next bad => simp;omega

theorem detected : detect ws = some d ↔
    0 < d ∧ d ≤ 15 ∧ 2^d ≤ ws.length ∧ ws = Aux.paddedTo ws.length (flat d) := by
  constructor
  · intro found
    rw [detect] at found
    split at found
    next hit => cases found;exact checked.mp hit
    next => contradiction
  · intro good
    have check := checked.mpr good
    have first : ws.headD 0 = d := by
      have eq := good.2.2.2
      rw [eq]
      have enough := Nat.two_pow_pos d
      rw [Aux.paddedTo,flat,show 2^d = 2^d-1+1 by omega,List.replicate_succ];rfl
    rw [detect,first,ite_eq_left check]

theorem optimal (room : ws.length ≤ limit) (fit : Fits ws 15) (full : used ws 15 = 32768) :
    ∃ xs, dispatch limit ws = some xs ∧ BestHeader limit ws xs ∧
      (describe limit ws).map List.length = some xs.length := by
  rw [dispatch]
  split
  next d hit =>
    obtain ⟨pos,bound,len,padded⟩ := detected.mp hit
    obtain ⟨_,_,_,⟨⟨code,read,canonical⟩,wins⟩⟩ := best pos bound (Nat.le_trans len room)
    have same : BestHeader limit ws (header limit d) := by
      refine ⟨⟨code,read,?_⟩,?_⟩
      · have h := (Aux.Canonical.pad (n := ws.length)).mpr canonical
        rwa [← padded] at h
      · intro other ys got shape
        have h : Aux.Has other (Aux.paddedTo ws.length (flat d)) := by rwa [← padded]
        exact wins _ _ got (Aux.Has.pad.mp h)
    obtain ⟨_,found,ok,_⟩ := optimal_description room fit full
    exact ⟨_,rfl,same,by rw [found,Option.map_some,Aux.agree ok same]⟩
  next =>
    obtain ⟨xs,h,ok,_,eq⟩ := Aux.Factor.exact limit ws room fit full
    exact ⟨xs,h,ok,eq⟩

end RCompress.Brotli.Run.FlatCost
