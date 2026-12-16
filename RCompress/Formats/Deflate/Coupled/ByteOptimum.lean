import RCompress.Formats.Deflate.Coupled.PairCosts
import RCompress.Formats.Deflate.Coupled.ReachableBytes

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

open RCompress.Deflate.Learned

def chooseModel (x : UInt8) : Model :=
  if shortIndex x.toNat then Pairs.model x
  else if 249 ≤ x.toNat then taller
  else if Region x.toNat then pick x else Pairs.model x

def encode (x : UInt8) := (chooseModel x).raw [.lit x]
def bits (x : UInt8) := (chooseModel x).bitCount [.lit x]
def optimum (x : UInt8) := if Region x.toNat then 12 else 13

theorem output (x : UInt8) :
    Single x (chooseModel x) (encode x) (bits x) ∧
    bits x ≤ 100 ∧ (Region x.toNat → bits x ≤ 96) ∧ (shortIndex x.toNat → bits x = 92) := by
  obtain ⟨on,_,cost⟩ := Pairs.paid x
  unfold bits encode chooseModel
  by_cases first : shortIndex x.toNat
  · have zero : Pairs.slack x.toNat = 0 := by
      unfold Pairs.slack Pairs.excess Pairs.edge
      unfold shortIndex at first
      omega
    have exact : Pairs.cost x.toNat = 92 := by simp [Pairs.cost,zero]
    rw [ite_eq_left first]
    exact ⟨Coupled.realize on,by omega⟩
  rw [ite_eq_right first]
  split
  next high =>
    have h := tall_price high
    exact ⟨Coupled.realize h.1,by have := h.2;omega,fun _ => by have := h.2;omega,
      fun bad => (first bad).elim⟩
  split
  next ok =>
    obtain ⟨live,size⟩ := selected ok
    exact ⟨Coupled.realize live,by omega,fun _ => size,fun bad => (first bad).elim⟩
  next no =>
    have := Pairs.maxCost x.toNat
    exact ⟨Coupled.realize on,by omega,fun bad => (no bad).elim,fun bad => (first bad).elim⟩

theorem size (x : UInt8) : (encode x).length = optimum x := by
  obtain ⟨wire,hi,small,_⟩ := output x
  obtain ⟨ok,eq,len⟩ := unique wire
  have floor := (minimum ok).1
  unfold optimum
  split
  next yes => have := small yes;omega
  next no =>
    have := excludes wire no
    omega

theorem optimal {b : Model} {x : UInt8} {v : Bytes} {m : Nat} (ok : Single x b v m) :
    (encode x).length ≤ v.length ∧ bits x ≤ m+3 := by
  obtain ⟨_,hi,small,exact⟩ := output x
  obtain ⟨on,eq,len⟩ := unique ok
  have floor := (minimum on).1
  rw [size,optimum]
  split
  next yes =>
    have := small yes
    by_cases low : shortIndex x.toNat
    · have := exact low;omega
    have := atLeast93 low ok
    omega
  next no =>
    have := excludes ok no
    omega

theorem penalty (x : UInt8) :
    ((Pairs.model x).raw [.lit x]).length ≤ (encode x).length+1 := by
  have := (Pairs.wire x).2
  rw [size,optimum]
  split <;> omega

end RCompress.Deflate.Coupled.Band
