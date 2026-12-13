import RCompress.Algorithms.HeaderPieces

/-!
Delete all code-18 commands. If at least one was removed, it can
be put first, making code 16 available to the residual zero run.
Keep both lengths and the exact price of the remaining commands.
-/
namespace RCompress.Deflate.Describe.Zeros
open RCompress.Deflate.Dynamic

def dropLong (p : Prices) : Prices := fun i => if i = 18 then 0 else p i

def longPrice (p : Prices) := p 18 + 7

def prior (prev : Option Nat) (k : Nat) := if k = 0 then prev else some 0

structure Residual (p : Prices) (prev : Option Nat) (n k m : Nat) (short : List Run) : Prop where
  low : m + 11*k ≤ n
  high : n ≤ m + 138*k
  enabled : 0 < k → 0 < p 18
  valid : Plan (dropLong p) (prior prev k) (List.replicate m 0) short

variable {p : Prices} {prev : Option Nat} {n k m : Nat} {rs : List Run} {r : Run}

theorem keep (legal : Allowed p prev r) (word : r.value prev = 0)
    (other : r.symbol ≠ 18) (k : Nat) :
    Allowed (dropLong p) (prior prev k) r ∧ r.value (prior prev k) = 0 ∧
    charge (dropLong p) r = charge p r := by
  obtain ⟨price,⟨cap,priorOk⟩,fit⟩ := legal
  simp only [Allowed,dropLong,other,↓reduceIte,charge,Run.enabled]
  by_cases same : r.symbol = 16
  · obtain ⟨v,rfl⟩ := Option.ne_none_iff_exists'.mp (priorOk.resolve_left (by simp [same]))
    simp [Run.value,same] at word
    subst v
    simp [prior,same,Run.value] at price fit ⊢
    exact ⟨price,fit⟩
  · simp [prior,Run.value,same,price,cap,fit] at word ⊢
    exact word

theorem remove (ok : Plan p prev (List.replicate n 0) rs) :
    ∃ k m short, Residual p prev n k m short ∧
      cost p rs = k * longPrice p + cost (dropLong p) short := by
  induction rs generalizing n prev with
  | nil =>
    cases n with
    | zero => exact ⟨0,0,[],⟨by decide,by decide,by simp,.empty _⟩,by simp [cost]⟩
    | succ j =>
      rw [List.replicate_succ] at ok
      obtain ⟨_,_,_,eq,_⟩ := ok.start;contradiction
  | cons r rs ih =>
    cases n with
    | zero => have := ok.nil;contradiction
    | succ n =>
      obtain ⟨x,tail,eq,mem,rest⟩ := take_first ok
      cases eq
      obtain ⟨valid,value,bound⟩ := available_iff.mp mem
      obtain ⟨k,m,ys,⟨lo,hi,en,good⟩,price⟩ := ih rest
      have prevEq : prior (some 0) k = some 0 := by simp [prior]
      rw [prevEq] at good
      by_cases long : r.symbol = 18
      · have pos : 0 < p 18 := long ▸ valid.1
        have range := valid.2.2
        have fee : charge p r = longPrice p := by simp [charge,long,longPrice,countBits]
        simp only [Run.count,long,countBits] at range lo hi bound
        refine ⟨k+1,m,ys,⟨?_,?_,fun _ => pos,good⟩,?_⟩
        · simp at range lo bound;omega
        · simp at range hi bound;omega
        · rw [cost_cons,fee,price,Nat.succ_mul];omega
      · obtain ⟨short,word,fee⟩ := keep valid value long k
        have path := Plan.step short (xs := List.replicate m 0) (rs := ys)
          (by rw [word];exact good)
        rw [word,List.replicate_append_replicate] at path
        refine ⟨k,r.count+m,r::ys,⟨by omega,by omega,en,path⟩,?_⟩
        rw [cost_cons,cost_cons,price,fee];omega

theorem restore {xs : List Nat} (valid : Plan (dropLong p) prev xs rs) :
    Plan p prev xs rs ∧ cost p rs = cost (dropLong p) rs := by
  induction valid with
  | empty => exact ⟨.empty _,rfl⟩
  | @step prev r xs rs allowed _ ih =>
    have existsCode := allowed.1
    have other : r.symbol ≠ 18 := by intro h;simp [dropLong,h] at existsCode
    rw [dropLong,ite_eq_right other] at existsCode
    exact ⟨.step ⟨existsCode,allowed.2⟩ ih.1,by simp [charge,dropLong,other,ih.2]⟩

/-- A sum of k integers in [11,138] has no gaps in its range. -/
theorem reserve (p : Prices) (k n : Nat) (prev : Option Nat) (lo : 11*k ≤ n)
    (hi : n ≤ 138*k) (enabled : 0 < k → 0 < p 18) :
    ∃ rs, Plan p prev (List.replicate n 0) rs ∧ cost p rs = k * longPrice p := by
  induction k generalizing n prev with
  | zero =>
    have eq : n = 0 := by omega
    subst n
    exact ⟨[],.empty _,by simp [cost]⟩
  | succ k ih =>
    let extra := min 127 (n - 11*(k+1))
    let head : Run := ⟨18,extra⟩
    let left := n - (extra+11)
    have legal : Allowed p prev head :=
      ⟨enabled (Nat.zero_lt_succ _),⟨Nat.le_refl _,.inl (by decide : 18 ≠ 16)⟩,
        show extra < 128 by unfold extra;omega⟩
    obtain ⟨rs,tail,price⟩ := ih left (some 0) (by unfold left extra;omega)
      (by unfold left extra;omega) (fun _ => enabled (Nat.zero_lt_succ _))
    have headCount : head.count = extra+11 := rfl
    have headValue : head.value prev = 0 := rfl
    have next := Plan.step legal (xs := List.replicate left 0) (rs := rs)
      (by rw [headValue];exact tail)
    rw [headCount,headValue,List.replicate_append_replicate,
      show extra+11+left = n by unfold left extra;omega] at next
    refine ⟨head::rs,next,?_⟩
    rw [cost_cons,price,show charge p head = longPrice p by rfl,Nat.succ_mul];omega

theorem rebuild (ok : Residual p prev n k m rs) :
    ∃ full, Plan p prev (List.replicate n 0) full ∧
      cost p full = k*longPrice p + cost (dropLong p) rs := by
  obtain ⟨lo,hi,en,valid⟩ := ok
  obtain ⟨tail,charge⟩ := restore valid
  obtain ⟨front,path,price⟩ := reserve p k (n-m) prev (by omega) (by omega) en
  have eq : (List.replicate (n-m) 0).getLast?.or prev = prior prev k := by
    by_cases none : k = 0
    · simp [prior,none,show n-m = 0 by omega]
    · rw [List.getLast?_replicate,ite_eq_right (by omega),prior,ite_eq_right none]
      rfl
  have full := path.append (ys := List.replicate m 0) (ss := rs) (by rwa [eq])
  rw [List.replicate_append_replicate,Nat.sub_add_cancel (by omega)] at full
  exact ⟨front++rs,full,by rw [cost_append,price,charge]⟩

/-- A valid DEFLATE header has at most 318 widths. Four or more
    long commands can be replaced by exactly three with no suffix. -/
theorem three (size : n ≤ 318) (ok : Plan p prev (List.replicate n 0) rs) :
    ∃ k m short, k < 4 ∧ Residual p prev n k m short ∧
      k*longPrice p + cost (dropLong p) short ≤ cost p rs := by
  obtain ⟨k,m,ys,feasible,price⟩ := remove ok
  by_cases limit : k < 4
  · exact ⟨k,m,ys,limit,feasible,Nat.le_of_eq price.symm⟩
  have enough := feasible.low
  have lower := Nat.mul_le_mul_right (longPrice p) (show 3 ≤ k by omega)
  exact ⟨3,0,[],by decide,⟨by omega,by omega,fun _ => feasible.enabled (by omega),.empty _⟩,
    by rw [price];change 3*longPrice p+0 ≤ _;omega⟩

end RCompress.Deflate.Describe.Zeros
