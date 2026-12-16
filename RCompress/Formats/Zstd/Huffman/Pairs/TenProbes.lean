import RCompress.Formats.Zstd.Huffman.Pairs.FourCheck

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

def required (n : Nat) :=
  [0,1,2,3,4,5,end1 n,end2 n,end3 n,end4 n]

def acceptsAt (n i : Nat) (u : UInt8) :=
  if i < 6 then u == atList (jump n) i
  else if i = end4 n then flag (lastCount n) u else flag (chunk n) u

theorem distinctProbes (n : Nat) : (required n).Nodup ∧ (required n).length = 10 := by
  have := ordered n
  simp [required]
  omega

theorem within {n i : Nat} (mem : i ∈ required n) : i < fourSize n := by
  have := ordered n
  simp [required] at mem
  omega

theorem allProbes (n : Nat) (get : Nat → UInt8) :
    (jumpMatches n get && flags n get) ↔
      ∀ i ∈ required n, acceptsAt n i (get i) := by
  have h := ordered n
  have mask : required n = List.range 6 ++ [end1 n,end2 n,end3 n,end4 n] := rfl
  have last (i : Nat) (pos : 6 ≤ i) (earlier : i < end4 n) :
      acceptsAt n i (get i) = flag (chunk n) (get i) := by
    rw [acceptsAt,ite_eq_right (by omega),ite_eq_right (by omega)]
  have high : acceptsAt n (end4 n) (get (end4 n)) = flag (lastCount n) (get (end4 n)) := by
    rw [acceptsAt,ite_eq_right (by omega),ite_eq_left rfl]
  rw [mask,List.forall_mem_append, Bool.and_eq_true]
  have entire : jumpMatches n get ↔ ∀ i ∈ List.range 6, acceptsAt n i (get i) := by
    simp only [jumpMatches,List.all_eq_true,List.mem_range]
    exact forall_congr' (fun i => forall_congr' (fun hi => by rw [acceptsAt,ite_eq_left hi]))
  rw [entire,flags]
  simp only [List.forall_mem_cons,Bool.and_eq_true,
    last _ (by omega : 6 ≤ end1 n) (by omega),last _ (by omega : 6 ≤ end2 n) (by omega),
    last _ (by omega : 6 ≤ end3 n) (by omega),high,and_assoc]
  simp

theorem rejects (n i : Nat) : ∃ u, acceptsAt n i u = false := by
  unfold acceptsAt
  by_cases low : i < 6
  · simp only [low,↓reduceIte]
    by_cases e : atList (jump n) i = 0
    · exact ⟨1,by rw [e];rfl⟩
    · exact ⟨0,by simp [Ne.symm e]⟩
  refine ⟨0,?_⟩
  simp only [ite_eq_right low,flag]
  split <;> split <;> rfl

end RCompress.Zstd.Huffman.Pairs
