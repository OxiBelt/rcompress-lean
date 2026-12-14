import RCompress.Algorithms.JoinOptimal

namespace RCompress.Deflate.Splice.Align
open Wire

def volume (xs : List Chunk) := (xs.map fun x => price x.data).sum
def extra (xs : List Chunk) := (xs.map Chunk.weight).sum

theorem rounded (p : Nat) (xs : List Piece) :
    ceiling (endAt p xs) + (if saves p (lead xs) then 1 else 0) =
      ceiling p + price xs := by
  have cost := offset p 0 xs
  have share := packedSum p (lead xs)
  rw [start]
  simp only [charge,Nat.zero_add] at cost ⊢
  unfold endAt;omega

theorem pay (p : Nat) (a : Action) :
    ceiling p ≤ ceiling (endAt p (pieces p a)) ∧
    ceiling (endAt p (pieces p a)) ≤ ceiling p+5 := by
  rw [← open_eq]
  cases a <;> simp only [openAt,ticks,padding,ceiling] <;> omega

variable {r : Dynamic.Rule} {p : Nat} {xs : List Chunk} {out : List Piece} {v : Bill}

theorem Plan.range (path : Plan r compact p xs out v) :
    ceiling p + volume xs ≤ ceiling v.finish + xs.length ∧
    ceiling v.finish ≤ ceiling p + volume xs + 5*xs.length ∧
    v.inserted ≤ 3*xs.length ∧ v.shifts ≤ extra xs := by
  induction path with
  | finish _ mode =>
    change _ = [] at mode
    subst_vars
    simp [volume,extra]
  | @step p pad x xs tail w _ mode _ ih =>
    change ∃ a ∈ menu p, pad = pieces p a at mode
    obtain ⟨a,_,rfl⟩ := mode
    have paid := pay p a
    have own := rounded (endAt p (pieces p a)) x.data
    have held := bound p a
    have shift : work x (endAt p (pieces p a)) ≤ x.weight := by unfold work;split <;> omega
    simp only [volume,extra,List.map_cons,List.sum_cons,List.length_cons,Bill.pay] at ih ⊢
    split at own <;> omega

def basePrice (p : Nat) (xs : List Chunk) := volume xs + (ceiling p-p/8)

def Close (p : Nat) (xs : List Chunk) (m : Metric) :=
  basePrice p xs ≤ m.bytes+xs.length ∧ m.bytes ≤ basePrice p xs+5*xs.length ∧
  m.blocks ≤ 3*xs.length ∧ m.shifts ≤ extra xs

theorem near {q : Quote} (mem : q ∈ routes xs p) : Close p xs q.score := by
  obtain ⟨ps,v,ok,fee⟩ := realize mem
  have span := (checked .complete ok).range
  have low := lower ok
  rw [fee,Close,metric]
  simp only [basePrice,ceiling] at span ⊢
  omega

end RCompress.Deflate.Splice.Align
