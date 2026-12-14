import RCompress.Formats.Deflate.DonorPiece
import RCompress.Cost.DonorBound

namespace RCompress.Deflate.Variant.Donor
open LZ Wire RCompress.Deflate.Dynamic

def tally (ts : List Token) :=
  (Training.left ts).foldl PrefixCode.bump (Array.replicate 286 0)

def get (a : Array Nat) (i : Nat) := a[i]?.getD 0

theorem table_size (ts : List Token) : (tally ts).size = 286 := by simp [tally]

theorem get_eq (ts : List Token) {s : Nat} (lt : s < 286) :
    get (tally ts) s = histogram ts s := by
  have h := PrefixCode.frequency (Training.left ts) lt
  simpa [get,tally,histogram,PrefixCode.width,PrefixCode.histogram] using h

def pairs : List Choice :=
  (List.range 285).flatMap fun i => [⟨i,false⟩,⟨i,true⟩]

abbrev Allowed (b : Books) := {x : Choice // Can b x}

def listed (b : Books) : List (Allowed b) :=
  (pairs.filter (fun x => decide (Can b x))).attachWith (Can b)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

def use (a : Array Nat) (x : Choice) := x.split || get a x.symbol == 0

def candidates (b : Books) (a : Array Nat) :=
  (listed b).filter fun x => use a x.val

variable {b : Books} {x : Choice} {ts : List Token}

theorem listed_mem (ok : Can b x) : (⟨x,ok⟩ : Allowed b) ∈ listed b := by
  have mem : x ∈ pairs := by
    apply List.mem_flatMap.mpr
    refine ⟨x.symbol,List.mem_range.mpr ok.1,?_⟩
    cases x with
    | mk i split => cases split <;> simp
  simp [listed,mem,ok]

theorem represented (ok : Can b x) :
    (⟨x,ok⟩ : Allowed b) ∈ candidates b (tally ts) ↔ permits ts x := by
  have lt : x.symbol < 286 := Nat.lt_succ_of_lt ok.1
  simp [candidates,listed_mem ok,use,get_eq ts lt,histogram,permits,List.count_eq_zero]

theorem inhabited (base : Base b) (ts : List Token) :
    candidates b (tally ts) ≠ [] := by
  obtain ⟨_,ok,split,_⟩ := always base
  exact List.ne_nil_of_mem ((represented ok).mpr (Or.inl split))

end RCompress.Deflate.Variant.Donor
