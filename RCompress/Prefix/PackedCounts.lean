import RCompress.Prefix.CountLookup

/-!
Memoize the shifted partial sums across population thresholds. Index
the previous row through twice the parent count. No branching expansion
of all smaller cardinalities occurs at lookup time.
-/
namespace RCompress.PrefixCode.Threshold.Cache
open Series Enumerate

abbrev RowData := Array Nat
abbrev Cache := Array RowData

def entry (row : RowData) (i : Nat) := row[i]?.getD 0

def buildRow (prev : Nat → Nat) : Nat → RowData
  | 0 => #[prev 0]
  | k+1 =>
    let row := buildRow prev k
    row.push ((entry row k + prev (k+1) * radix^(k+1)) % top)

theorem row_size (prev : Nat → Nat) (k : Nat) : (buildRow prev k).size = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [buildRow,ih]

theorem row_correct (prev : Nat → Nat) (k i : Nat) (le : i ≤ k) :
    entry (buildRow prev k) i = upto prev i := by
  induction k generalizing i with
  | zero => rw [show i = 0 by omega]; rfl
  | succ k ih =>
    rw [buildRow,entry,Array.getElem?_push,row_size]
    by_cases small : i < k+1
    · rw [ite_eq_right (Nat.ne_of_lt small)]; exact ih i (by omega)
    · rw [show i = k+1 by omega,ite_eq_left rfl,Option.getD_some,
        ih k (Nat.le_refl _),upto]

def read (t : Cache) (r k : Nat) := entry (t[r]?.getD #[]) k

def previous (t : Cache) : Nat → Nat → Nat
  | 0,_ => (top-1)/(radix-1)
  | r+1,p => read t r (min 254 (2*p))

def build : Nat → Cache
  | 0 => #[]
  | r+1 =>
    let old := build r
    old.push (buildRow (previous old r) 254)

theorem size (n : Nat) : (build n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build,ih]

theorem correct {r n k : Nat} (le : r < n) (cap : k ≤ 254) :
    read (build n) r k = upto (layer r) k := by
  induction n generalizing r k with
  | zero => contradiction
  | succ n ih =>
    rw [read,build,Array.getElem?_push,size]
    by_cases eq : r = n
    · subst r
      rw [ite_eq_left rfl,Option.getD_some,row_correct _ _ _ cap]
      have same : previous (build n) n = layer n := by
        funext p
        cases n with
        | zero => rfl
        | succ n =>
          rw [previous,layer]
          exact ih (by omega) (Nat.min_le_left ..)
      rw [same]
    · rw [ite_eq_right eq]
      exact ih (by omega) cap

def before (t : Cache) (r b : Nat) : Nat → Nat
  | 0 => 0
  | x+1 => digit (read t r x) b

theorem prefix_eq {n r b x : Nat} (cap : n ≤ 10) (level : r < n) (budget : b ≤ 254)
    (le : x ≤ b+1) :
    before (build n) r b x = prefixSum (fun i => count r i (b-i)) x := by
  cases x with
  | zero => rfl
  | succ x =>
    have room : r+1 ≤ 10 := by omega
    rw [before,correct level (by omega),prefix_correct room (Series.correct (by omega)),
      Series.read budget (fun i lt => sum_small room x lt),partialSum,
      Nat.min_eq_right (by omega : x ≤ b)]

end RCompress.PrefixCode.Threshold.Cache
