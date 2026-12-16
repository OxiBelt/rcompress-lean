import RCompress.Formats.Deflate.Learned.LearnedSharp
import RCompress.Algorithms.Waves.TransferWitness
import RCompress.Formats.Zstd.Group

namespace RCompress.Deflate.Learned.Skyline
open LZ Wave Wave.Joint

def ones (w : Nat) : Bytes := List.replicate (anchor-3-(w-1)) 1
def head (w : Nat) : Bytes := [0,0,0] ++ ones w
def history (w : Nat) : Bytes := head w ++ List.replicate (w-1) 0
def target : Bytes := [0,0,0]

variable {w d i : Nat}

theorem extent (sat : w ≤ 16385) : (history w).length = anchor := by
  simp only [history,head,ones,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,anchor]
  omega

theorem mark (sat : w ≤ 16385) (lo : 3 ≤ i) (hi : i < anchor-(w-1)) :
    (history w)[i]? = some 1 := by
  have len : (head w).length = anchor-(w-1) := by
    simp only [head,ones,List.length_append,List.length_replicate,List.length_cons,
      List.length_nil,anchor]
    omega
  rw [history,List.getElem?_append_left (by rwa [len]),head,
    List.getElem?_append_right (show ([0,0,0] : Bytes).length ≤ i from lo),ones,
    List.getElem?_replicate_of_lt]
  change i-3 < anchor-3-(w-1)
  omega

theorem far_match (sat : w ≤ 16385) : Copy (history w) anchor target := by
  refine ⟨by decide,by rw [extent sat];exact Nat.le_refl _,?_⟩
  intro j jl
  rw [extent sat,Nat.sub_self,Nat.zero_add]
  simp only [history,head,List.append_assoc]
  exact (List.getElem?_append_left jl).symm

theorem copy_iff (sat : w ≤ 16385) : Copy (history w) d target ↔ Shape w d := by
  constructor
  · rintro ⟨positive,room,ok⟩
    refine ⟨positive,?_⟩
    rw [extent sat] at room
    by_cases eq : d = anchor
    · exact .inr eq
    left
    apply Nat.lt_of_not_ge
    intro huge
    let j := if d+3 ≤ anchor then 0 else 2
    have short : j < target.length := by unfold j;split <;> decide
    have bound : 3 ≤ anchor-d+j ∧ anchor-d+j < anchor-(w-1) := by
      unfold j
      unfold anchor at *
      split <;> omega
    have bad := ok j short
    rw [extent sat,List.getElem?_append_left (by rw [extent sat];omega),
      mark sat bound.1 bound.2] at bad
    unfold j at bad
    split at bad <;> contradiction
  · rintro ⟨pos,small|rfl⟩
    · exact (Direct.Shape.zeros pos (by omega : d ≤ w-1) 3).older (head w)
    · exact far_match sat

end RCompress.Deflate.Learned.Skyline
