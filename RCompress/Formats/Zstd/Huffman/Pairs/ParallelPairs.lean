import RCompress.Formats.Zstd.Huffman.Pairs.FourCosts

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

def two (a : Origin) (u : UInt8) := [restore a (lo u),restore a (hi u)]
def expand (a : Origin) (bs : Bytes) := bs.flatMap (two a)

theorem inversePair {a : Origin} {x y : UInt8} (ok : Inside a x) (yes : Inside a y) :
    two a (lane a x y) = [x,y] := by
  obtain ⟨l,r⟩ := split (shift ok).1 (shift yes).1
  rw [two,lane,l,r,(shift ok).2,(shift yes).2]

theorem trim {a : Origin} {xs : Bytes} (ok : Valid a xs) :
    (expand a (place a xs)).take xs.length = xs := by
  match xs with
  | [] => simp
  | [x] =>
    obtain ⟨le,eq⟩ := shift (ok x List.mem_cons_self)
    have loCode := (split le (by decide : 1 < 16)).1
    simp [expand,place,two,loCode,eq]
  | x::y::zs =>
    obtain ⟨p,h⟩ := List.forall_mem_cons.mp ok
    obtain ⟨q,tail⟩ := List.forall_mem_cons.mp h
    have eq : expand a (place a (x::y::zs)) = [x,y] ++ expand a (place a zs) := by
      rw [place,expand,List.flatMap_cons,inversePair p q]
      rfl
    rw [eq,List.length_cons,List.length_cons,List.cons_append,List.cons_append,
      List.nil_append,List.take_succ_cons,List.take_succ_cons,trim tail]

def independent (a : Origin) (n : Nat) (bs : Bytes) :=
  if check n bs then some ((expand a bs).take n).reverse else none

theorem independent_eq (a : Origin) (n : Nat) (bs : Bytes) :
    independent a n bs = readStream (book a).alphabet n bs := by
  have h := test a n bs
  rw [independent,← h]
  cases e : readStream (book a).alphabet n bs with
  | none => rfl
  | some xs =>
    obtain ⟨len,v,eq⟩ := stream_iff.mp (stream_exact.mp e)
    have rev : Valid a xs.reverse := fun x h => v _ (List.mem_reverse.mp h)
    have good := trim rev
    rw [List.length_reverse] at good
    rw [eq,encode,← len,good,List.reverse_reverse]
    rfl

theorem batches (a : Origin) (blocks : List Bytes) :
    blocks.flatMap (expand a) = expand a blocks.flatten := by
  induction blocks with
  | nil => rfl
  | cons xs xss ih => rw [List.flatMap_cons,List.flatten_cons,ih,expand,expand,expand,List.flatMap_append]

end RCompress.Zstd.Huffman.Pairs
