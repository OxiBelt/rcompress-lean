import RCompress.Algorithms.GroupScan
import RCompress.Core.FeeRuns

namespace RCompress.LZ.Bellman
open RMQ

theorem scan_append (len : Nat → Nat) (dist : Nat) (f : Values)
    (i d lo : Nat) (prev : Node) (m n : Nat) :
    scanCosts len dist f i d lo prev (m+n) = scanCosts len dist f i d (lo+m)
      (scanCosts len dist f i d lo prev m) n := by
  induction m generalizing lo prev with
  | zero => rw [Nat.zero_add,scanCosts,Nat.add_zero]
  | succ m ih =>
    rw [Nat.succ_add,scanCosts,scanCosts,ih]
    rw [show lo+1+m = lo+(m+1) by omega]

def parts (p : RMQ.Plan) (a : Cache) (runs : Array Run) (dist : Nat) (f : Values)
    (i d lo : Nat) (prev : Node) : Nat → Nat → Node
  | 0,_ | _,0 => prev
  | fuel+1,n+1 =>
    let r := RMQ.read runs lo
    let m := min r.more n
    let h := grouped p a f (r.price+dist) i d lo prev (m+1)
    parts p a runs dist f i d (lo+(m+1)) h fuel (n-m)

variable {p : RMQ.Plan} {a : Cache} {f : Values} {i top : Nat}

theorem parts_eq (ok : Live p a f (i+1) top) (len : Nat → Nat) (dist d lo : Nat)
    (prev : Node) (fuel n : Nat) (pos : 0 < lo) (fits : n ≤ fuel)
    (inside : i+lo+n ≤ top+1) (near : lo+n ≤ p.horizon+1) :
    parts p a (RMQ.build len p.horizon) dist f i d lo prev fuel n =
      scanCosts len dist f i d lo prev n := by
  induction fuel generalizing lo prev n with
  | zero =>
    have : n = 0 := by omega
    subst n;rfl
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      let r := RMQ.read (RMQ.build len p.horizon) lo
      let m := min r.more n
      have le : m ≤ n := Nat.min_le_right ..
      have smaller : m ≤ r.more := Nat.min_le_left ..
      have same : Uniform len lo (p.horizon+1) r := read_ok _ _ _ (by omega)
      have part : scanCosts len dist f i d lo prev (n+1) =
          scanCosts len dist f i d (lo+(m+1))
            (scanCosts len dist f i d lo prev (m+1)) (n-m) := by
        rw [← scan_append,show m+1+(n-m) = n+1 by omega]
      have flatPart := constant_eq len dist f (r.price+dist) i d lo prev (m+1)
        (fun j l h => congrArg (· + dist) (same.flat j l (by omega)))
      have ready := grouped_eq ok (r.price+dist) d lo prev (m+1) pos (by omega) (by omega)
      rw [part,flatPart,← ready,parts]
      exact ih _ _ _ (by omega) (by omega) (by omega) (by omega)

def cached (p : RMQ.Plan) (a : Cache) (runs : Array Run) (len : Nat → Nat) (dist : Nat)
    (f : Values) (i d lo : Nat) (prev : Node) (n : Nat) :=
  if n < p.group then scanCosts len dist f i d lo prev n
  else parts p a runs dist f i d lo prev n n

theorem cached_eq (ok : Live p a f (i+1) top) (len : Nat → Nat) (dist d lo : Nat)
    (prev : Node) (n : Nat) (pos : 0 < lo)
    (inside : i+lo+n ≤ top+1) (near : lo+n ≤ p.horizon+1) :
    cached p a (RMQ.build len p.horizon) len dist f i d lo prev n =
      scanCosts len dist f i d lo prev n := by
  rw [cached]
  split
  · rfl
  · exact parts_eq ok _ _ _ _ _ _ _ pos (Nat.le_refl _) inside near

end RCompress.LZ.Bellman
