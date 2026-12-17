import RCompress.Formats.Brotli.Snapshots.MaskWitness

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

def pick (n : Nat) (q r : State) : UInt8 :=
  Joint.sample ((Joint.alphabet.find? fun t => child n q t == r).getD (0,0))

theorem pick_eq {n : Nat} {q r : State} (hit : r ∈ edges n q) :
    child n q (Joint.tag (pick n q r)) = r := by
  rw [edges,List.mem_eraseDups,List.mem_map] at hit
  unfold pick
  cases h : Joint.alphabet.find? fun t => child n q t == r with
  | none =>
    obtain ⟨t,mem,eq⟩ := hit
    exact False.elim (List.find?_eq_none.mp h t mem (beq_iff_eq.mpr eq))
  | some t =>
    rw [Option.getD_some,Joint.selected (List.mem_of_find?_eq_some h)]
    have ok := List.find?_some h
    exact beq_iff_eq.mp ok

def witness : Nat → State → Pair → Bytes
  | 0, _, _ => []
  | n+1, q, p =>
    let z := tail p
    let r := arrival z
    pick n q r :: witness n r z

theorem witness_length (n : Nat) (q : State) (p : Pair) : (witness n q p).length = n := by
  induction n generalizing q p with
  | zero => rfl
  | succ n ih => rw [witness,List.length_cons,ih]

theorem witness_iff (n : Nat) (q : State) (p : Pair) :
    Possible n q p ↔ observe q (witness n q p) = p := by
  refine ⟨?_,fun h => ⟨_,witness_length ..,h⟩⟩
  induction n generalizing q p with
  | zero => intro h;exact ((nil q p).mp h).symm
  | succ n ih =>
    intro ok
    obtain ⟨eq,h,rest⟩ := (deterministic ..).mp ok
    rw [witness,cons,witness_length,pick_eq h,ih _ _ rest,eq]

def language : Nat → State → List Pair
  | 0, _ => [([],[])]
  | n+1, q => (edges n q).flatMap fun r => (language n r).map (emit q)

theorem mem_iff (n : Nat) (q : State) (p : Pair) :
    p ∈ language n q ↔ Possible n q p := by
  induction n generalizing q p with
  | zero => rw [language,List.mem_singleton,nil]
  | succ n ih => simp only [language,List.mem_flatMap,List.mem_map,ih,peel]

end RCompress.Brotli.Snapshots
