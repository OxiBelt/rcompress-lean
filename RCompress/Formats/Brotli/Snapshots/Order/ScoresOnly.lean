import RCompress.Formats.Brotli.Snapshots.Order.StableMaximum

namespace RCompress.Brotli.Snapshots.OrderDP

structure Codec (α : Type) where
  put : Link → α
  get : α → Link

def direct : Codec Link := ⟨id,id⟩

namespace Codec

variable {α : Type}

def lookup (fmt : Codec α) (a : Array α) (m : Nat) :=
  (a[m]?.map fmt.get).getD ⟨0,0⟩

def next (fmt : Codec α) (n : Nat) (gain : Reward) (a : Array α) (m : Nat) :=
  choose (gain m) (members n m) (fun i => (fmt.lookup a (drop m i)).total)

def tabulate (fmt : Codec α) (n : Nat) (gain : Reward) (k : Nat) :=
  (List.range k).foldl (fun a m => a.push (fmt.put (fmt.next n gain a m))) #[]

def atCell (fmt : Codec α) (n : Nat) (gain : Reward) (m : Nat) :=
  fmt.next n gain (fmt.tabulate n gain m) m

def recover (fmt : Codec α) (n : Nat) (a : Array α) : Cell :=
  let m := 2^n-1
  ⟨(fmt.lookup a m).total,backtrack (fun j => (fmt.lookup a j).label) n m⟩

def optimize (fmt : Codec α) (n : Nat) (gain : Reward) :=
  let a := fmt.tabulate n gain (2^n)
  fmt.recover n a

def Exact (fmt : Codec α) (n : Nat) (gain : Reward) :=
  ∀ m, m < 2^n →
    let best := link (result n gain m)
    fmt.get (fmt.put best) = best

theorem grow (fmt : Codec α) (n : Nat) (gain : Reward) (k : Nat) :
    fmt.tabulate n gain (k+1) =
      (fmt.tabulate n gain k).push (fmt.put (fmt.atCell n gain k)) := by
  simp [atCell,tabulate,List.range_succ]

theorem size (fmt : Codec α) (n : Nat) (gain : Reward) (k : Nat) :
    (fmt.tabulate n gain k).size = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [grow,Array.size_push,ih]

theorem earlierEntry (fmt : Codec α) (n : Nat) (gain : Reward)
    {m k : Nat} (lt : m < k) :
    fmt.lookup (fmt.tabulate n gain k) m = fmt.get (fmt.put (fmt.atCell n gain m)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [lookup,grow,Array.getElem?_push,size]
    split
    next eq => subst k;rfl
    next => exact ih (by omega)

end Codec

end RCompress.Brotli.Snapshots.OrderDP
