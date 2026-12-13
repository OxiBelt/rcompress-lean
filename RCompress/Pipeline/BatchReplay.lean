import RCompress.Cost.TapeTraffic

namespace RCompress.LZ.Tape

def split (limit used : Nat) (rev : List Token) : List Token → List (List Token)
  | [] => if rev.isEmpty then [] else [rev.reverse]
  | t::ts =>
    if !rev.isEmpty && limit < used+t.size then
      rev.reverse :: split limit t.size [t] ts
    else split limit (used+t.size) (t::rev) ts

def packetsOf (limit : Nat) (ts : List Token) := split limit 0 [] ts

variable {limit used : Nat} {rev ts : List Token} {p : Limits} {h xs : Bytes}

theorem split_eq (limit used : Nat) (rev ts : List Token) :
    (split limit used rev ts).flatten = rev.reverse ++ ts := by
  induction ts generalizing used rev with
  | nil => cases rev <;> simp [split]
  | cons t ts ih =>
    rw [split]
    split <;> simp [ih,List.append_assoc]

theorem packets_eq (limit : Nat) (ts : List Token) : (packetsOf limit ts).flatten = ts :=
  split_eq limit 0 [] ts

theorem output_rev (ts : List Token) : output ts.reverse = output ts := by
  rw [output,List.map_reverse,List.sum_reverse];rfl

theorem split_size (start : output rev = used) (fit : used ≤ limit)
    (small : ∀ t ∈ ts, Token.size t ≤ limit) :
    ∀ xs ∈ split limit used rev ts, xs ≠ [] ∧ output xs ≤ limit := by
  induction ts generalizing used rev with
  | nil =>
    rw [split]
    split
    · simp
    next ne =>
      simp only [List.isEmpty_iff] at ne
      simp [ne,output_rev,start,fit]
  | cons t ts ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp small
    rw [split]
    split
    next full =>
      obtain ⟨nonempty,_⟩ := Bool.and_eq_true_iff.mp full
      rw [List.forall_mem_cons]
      refine ⟨?_,ih (by simp [output]) head tail⟩
      simp [output_rev,start,fit]
      intro eq;subst rev;contradiction
    next room =>
      have add : used+t.size ≤ limit := by
        cases rev with
        | nil => simp [output] at start;omega
        | cons => simp at room;omega
      exact ih (by change t.size + output rev = _;omega) add tail

theorem latency (live : Expands p h ts xs) (cap : max 1 p.maxLength ≤ limit) :
    ∀ ys ∈ packetsOf limit ts, ys ≠ [] ∧ output ys ≤ limit := by
  rw [packetsOf]
  refine split_size rfl (Nat.zero_le _) ?_
  induction live with
  | nil => simp
  | @cons history t ts first rest step _ ih =>
    rw [List.forall_mem_cons]
    refine ⟨?_,ih⟩
    cases t with
    | lit => change 1 ≤ limit;omega
    | copy d n =>
      have := step.1.2.2.2
      change n ≤ limit;omega

def batched (p : Limits) (h : Bytes) (k limit : Nat) (e : Engine) (ts : List Token) :=
  transmit p (openSession p h k) ((packetsOf limit ts).map (e,·))

theorem batched_eq (p : Limits) (h : Bytes) (k limit : Nat) (e : Engine) (ts : List Token) :
    observe (batched p h k limit e ts) = feed p (LZ.start p h k) ts := by
  have valid : (openSession p h k).ring.Holds p.window h := Ring.restored ..
  rw [batched,packets valid,List.flatMap_map]
  change feed p (LZ.start p h k) ((packetsOf limit ts).flatMap id) = _
  rw [List.flatMap_id,packets_eq]

end RCompress.LZ.Tape
