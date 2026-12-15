import RCompress.Spec.CommandCensus

namespace RCompress.Deflate.Describe.Number
open RCompress.Deflate.Dynamic

def peel (w n : Nat) (c : Counts) : Run × Counts :=
  let rest := n-c.least
  if 0 < c.t then (⟨18,min 127 rest⟩,{c with t := c.t-1})
  else if 0 < c.s then (⟨17,min 7 rest⟩,{c with s := c.s-1})
  else if 0 < c.d then (⟨w,0⟩,{c with d := c.d-1})
  else (⟨16,min 3 rest⟩,{c with r := c.r-1})

def expand (w : Nat) : Nat → Nat → Counts → List Run
  | 0,_,_ => []
  | steps+1,n,c =>
    let (r,tail) := peel w n c
    r::expand w steps (n-r.count) tail

def render (w n : Nat) (c : Counts) := expand w c.calls n c

variable {p : Prices} {w n : Nat} {seed : Bool} {r : Run} {c rest : Counts}

structure Choice (p : Prices) (w : Nat) (seed : Bool) (n : Nat) (c : Counts)
    (r : Run) (rest : Counts) : Prop where
  pick : Allowed p (prior w seed) r
  same : r.value (prior w seed) = w
  length : r.count ≤ n
  valid : Legal p w true (n-r.count) rest
  recovers : increment r.symbol rest = c
  decreases : rest.calls + 1 = c.calls

theorem choose (small : w < 16) (ok : Legal p w seed n c) (more : 0 < c.calls) :
    Choice p w seed n c (peel w n c).1 (peel w n c).2 := by
  unfold Legal Counts.least Counts.most at ok
  unfold Counts.calls at more
  unfold peel
  dsimp only [Counts.least]
  split
  next live =>
    constructor
    · simp [Allowed,countBits,Run.enabled];omega
    · simp [Run.value];omega
    · simp [Run.count];omega
    · simp [Run.count,Legal,Counts.least,Counts.most];omega
    · simp [increment,Nat.sub_add_cancel live]
    · simp [Counts.calls];omega
  next =>
    split
    next live =>
      constructor
      · simp [Allowed,countBits,Run.enabled];omega
      · simp [Run.value];omega
      · simp [Run.count];omega
      · simp [Run.count,Legal,Counts.least,Counts.most];omega
      · simp [increment,Nat.sub_add_cancel live]
      · simp [Counts.calls];omega
    next =>
      split
      next live =>
        have a : w ≠ 16 := by omega
        have b : w ≠ 17 := by omega
        have e : w ≠ 18 := by omega
        constructor
        · simp [Allowed,countBits,Run.enabled,a,b,e];omega
        · simp [Run.value,small]
        · simp [Run.count,small];omega
        · simp [Run.count,small,Legal,Counts.least,Counts.most];omega
        · simp [increment,a,b,e,Nat.sub_add_cancel live]
        · simp [Counts.calls];omega
      next =>
        have active : 0 < c.r := by omega
        have earlier : seed = true := by grind
        constructor
        · simp [Allowed,countBits,Run.enabled,earlier,prior];omega
        · simp [Run.value,earlier,prior]
        · simp [Run.count];omega
        · simp [Run.count,Legal,Counts.least,Counts.most];omega
        · simp [increment,Nat.sub_add_cancel active]
        · simp [Counts.calls];omega

end RCompress.Deflate.Describe.Number
