import RCompress.Formats.Zstd.Reverse.AnchorRegret
import RCompress.Formats.Zstd.Reverse.AnchorEvidence
import RCompress.Formats.Zstd.Joint.PhysicalBlock

namespace RCompress.Zstd.Backward.Anchor.Cycle
open LZ RCompress.Zstd.Quotient RCompress.Zstd.Seq

def pairTokens (d : Nat) := List.replicate 16 (Token.lit 0) ++ [.copy d 8,.copy d 8]
def piece := pairTokens 16 ++ pairTokens 15 ++ pairTokens 14 ++ pairTokens 13

def parse : Nat → List Token
  | 0 => [.lit 1]
  | n+1 => piece ++ parse n

def source (n : Nat) : Bytes := List.replicate (128*n) 0 ++ [1]

set_option maxRecDepth 4096 in
theorem block : Expands Group.limits [] piece (List.replicate 128 0) := by
  rw [← LZ.decode_iff]
  decide +kernel

theorem valid (n : Nat) : Expands Group.limits [] (parse n) (source n) := by
  induction n with
  | zero => exact literals Group.limits [] [1]
  | succ n ih =>
    rw [parse,expands_append]
    refine ⟨_,source n,block,?_,?_⟩
    · simpa only [List.append_nil,List.nil_append] using ih.older (List.replicate 128 0)
    · rw [source,source,← List.append_assoc,List.replicate_append_replicate]
      rw [show 128*(n+1) = 128+128*n by omega]

theorem requests (n : Nat) : asks 0 (parse n) = reps chunk n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parse,reps,← ih]
    rfl

theorem size_limit {n : Nat} (fit : n ≤ 1023) : (source n).length ≤ 131072 := by
  simp only [source,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem deficit {n : Nat} (fit : n ≤ 1023) {vs : List Nat} {t : Repeats}
    (ok : Realizes initial (asks 0 (parse n)) vs t) :
    (Search.serialize (parse n) vs).length = Anchor.quote initial (parse n)+2*n := by
  have shift := gap (n := n) (vs := vs) (t := t) (by rw [← requests];exact ok)
  rw [← requests] at shift
  have direct := Search.Compare.spell (valid n) initial 0
  have length := direct.length.symm.trans (List.length_map ..)
  have len := (Anchor.size initial (asks 0 (parse n))).trans length
  have cost := offset len (ok.length.trans length)
  have state := (invariant ((without_retag _ _ len).trans
    (without_retag _ _ (ok.length.trans length)).symm)).2.1
  have count : Joined.count (parse n) = 8*n := by
    clear fit shift cost state len length direct ok
    induction n with
    | zero => rfl
    | succ n ih =>
      change (((((((Joined.count (parse n)+1)+1)+1)+1)+1)+1)+1)+1 = _
      omega
  rw [← Floor.measured (valid n) ok (size_limit fit),formula,values,Floor.measure,
    Floor.measure,sectionSize,sectionSize,state]
  split
  next none =>
    rw [count_eq,Floor.size ok,count] at none
    omega
  next => omega

end RCompress.Zstd.Backward.Anchor.Cycle
