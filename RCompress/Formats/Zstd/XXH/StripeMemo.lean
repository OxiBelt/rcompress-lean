import RCompress.Formats.Zstd.XXH.StripeWords

namespace RCompress.Zstd.XXH.Periodic
open LZ.Exchange

/-- Lookup each phase from a pinned prefix. The fallback is evaluated
    only on a miss. -/
def table (a : Array UInt8) (d pins : Nat) :=
  ((List.range pins).map (word a d)).toArray

def lookup (a : Array UInt8) (d : Nat) (t : Array UInt64) (i : Nat) : UInt64 :=
  match t[i % quota d 8]? with
  | some value => value
  | none => word a d i

variable {a : Array UInt8} {d pins : Nat}

@[simp] theorem slots : (table a d pins).size = pins := by simp [table]

theorem agrees (hd : 0 < d) (a : Array UInt8) (pins : Nat) :
    lookup a d (table a d pins) = word a d := by
  funext i
  rw [lookup,table,List.getElem?_toArray,List.getElem?_map]
  by_cases small : i % quota d 8 < pins
  · rw [List.getElem?_range small,Option.map_some]
    exact congrArg load (periodic hd 8 i 8)
  · rw [List.getElem?_eq_none (by simp;omega)]
    rfl

def run (get : Nat → UInt64) (count : Nat) :=
  count.fold (fun i _ v => group get v (4*i)) base

theorem advance (get : Nat → UInt64) (k : Nat) :
    run get (k+1) = group get (run get k) (4*k) := Nat.fold_succ ..

theorem groups (a : Array UInt8) (d k : Nat) :
    Stripes (fragment a d 0 (32*k)) (run (word a d) k) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [Nat.mul_succ,split,Nat.zero_add,advance,← stripe_eq,
      show 8*(4*k) = 32*k by omega]
    exact .more ih size

def evaluate (a : Array UInt8) (d n pins : Nat) :=
  let t := table a d pins
  let stripes := n/32
  finalize n (run (lookup a d t) stripes) (fragment a d (32*stripes) (n%32))

theorem exact64 (hd : 0 < d) (a : Array UInt8) (n pins : Nat) :
    evaluate a d n pins = hash (LZ.periodic a.toList d n) := by
  rw [evaluate,agrees hd,← all]
  apply Eq.symm
  apply digest_iff.mp
  refine ⟨_,fragment a d (32*(n/32)) (n%32),_,groups a d (n/32),?_,?_,?_⟩
  · simpa only [Nat.zero_add,show 32*(n/32)+n%32 = n by omega] using
      split a d 0 (32*(n/32)) (n%32)
  · rw [size];omega
  · rw [size]

end RCompress.Zstd.XXH.Periodic
