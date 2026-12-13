import RCompress.Prefix.Histogram
import RCompress.Prefix.Counters

namespace RCompress.PrefixCode.Numerals
open Wire

/-- A single width histogram followed by a scan produces the initial
    canonical numbers for the longer-first order. Skip width zero. -/
def advance (n count : Nat) := 2*n - count
def starts (ls : List Nat) (d : Nat) :=
  ((histogram (d+1) ls).tail.scanl advance 1).toArray

variable {ls : List Nat} {i d k : Nat} {a : Array Nat}

theorem initial (ls : List Nat) (live : k ≤ d) :
    (starts ls d)[k]? = some (base .longerFirst ls k) := by
  let h := (histogram (d+1) ls).tail
  have n : h.length = d := by simp [h]
  have bound : k ≤ h.length := by omega
  simp only [starts,List.getElem?_toArray,List.getElem?_scanl]
  rw [ite_eq_left bound]
  change some ((h.take k).foldl advance 1) = _
  congr 1
  clear bound
  induction k with
  | zero => rfl
  | succ k ih =>
    have hi : k < h.length := by omega
    have val : h[k] = ls.count (k+1) := by
      have found : h[k]? = some (ls.count (k+1)) := by
        unfold h
        rw [List.getElem?_tail]
        have inRange : k+1 < d+1 := by omega
        have ok := frequency ls inRange
        have present := List.getElem?_eq_getElem (by simpa : k+1 < (histogram (d+1) ls).length)
        rw [width,present,Option.getD_some] at ok
        rw [present,ok]
      exact (List.getElem?_eq_some_iff.mp found).choose_spec
    rw [List.take_succ_eq_append_getElem hi,List.foldl_append,ih (by omega),val]
    simp only [List.foldl_cons,List.foldl_nil,base,advance,used,Nat.pow_succ,Nat.mul_sub]
    omega

def entries (a : Array Nat) : List Nat → List Reservoir
  | [] => []
  | k::ks =>
    let v := if k = 0 then 0 else a[k]?.getD 0
    ⟨v,k⟩ :: entries (a.modify k (·+1)) ks

theorem place (safe : Arena ls a) (hit : ls[i]? = some k) :
    (entries a ls)[i]? = some ⟨if k = 0 then 0 else a[k]?.getD 0 + (ls.take i).count k,k⟩ := by
  induction ls generalizing a i with
  | nil => simp at hit
  | cons x xs ih =>
    cases i with
    | zero =>
      cases hit
      simp [entries]
    | succ i =>
      have tail : xs[i]? = some k := hit
      have next : Arena xs (a.modify x (·+1)) :=
        fun y m => by simpa using safe y (List.mem_cons_of_mem _ m)
      have range : k < a.size := safe k (List.mem_cons_of_mem _ (List.mem_of_getElem? tail))
      simp only [entries,List.getElem?_cons_succ,ih next tail,List.take_succ_cons,List.count_cons,
        Array.getElem?_modify,Array.getElem?_eq_getElem range]
      by_cases eq : x = k
      · subst x;simp [Nat.add_assoc,Nat.add_comm]
      · simp [eq]

def compile (ls : List Nat) (d : Nat) := (entries (starts ls d) ls).toArray

def lookup (tab : Array Reservoir) (i : Nat) := tab[i]?.getD ⟨0,0⟩

theorem count (a : Array Nat) (ls : List Nat) : (entries a ls).length = ls.length := by
  induction ls generalizing a with
  | nil => rfl
  | cons k ks ih => simp [entries,ih]

theorem full (valid : Fits ls d) (i : Nat) :
    let field := lookup (compile ls d) i
    field.Valid ∧ field.size = width ls i ∧ field.bits = (word .longerFirst ls i).reverse := by
  have safe : Arena ls (starts ls d) := by
    intro k h
    have := valid.2 _ h
    simp [starts];omega
  dsimp only [lookup,compile]
  rw [List.getElem?_toArray]
  cases hit : ls[i]? with
  | none =>
    have outside : ls.length ≤ i := List.getElem?_eq_none_iff.mp hit
    have out : (entries (starts ls d) ls).length ≤ i := by rw [count];exact outside
    rw [List.getElem?_eq_none out]
    simp [word,width,hit,high,Reservoir.bits,Reservoir.Valid,low]
  | some k =>
    have le := valid.2 k (List.mem_of_getElem? hit)
    rw [place safe hit,initial ls le,Option.getD_some]
    by_cases empty : k = 0
    · subst k
      simp [word,width,hit,high,Reservoir.bits,Reservoir.Valid,low]
    · have fits := numeral_fits .longerFirst valid (show Present ls i k from ⟨hit,by omega⟩)
      simp only [empty,↓reduceIte,word,width,hit,Option.getD_some,high,List.reverse_reverse]
      exact ⟨fits,True.intro,rfl⟩

end RCompress.PrefixCode.Numerals
