import RCompress.Algorithms.ZeroPrices
import RCompress.Cost.JointHeader

namespace RCompress.Deflate.Describe.Zeros
open RCompress.Deflate.Dynamic Joint

def Bound (bs : List Batch) := ∀ b ∈ bs, b.size ≤ 318

def longest : List Batch → Nat
  | [] => 0
  | b::bs => max b.size (longest bs)

theorem size_range (bs : List Batch) (n : Nat) :
    longest bs ≤ n ↔ ∀ b ∈ bs, b.size ≤ n := by
  induction bs with
  | nil => simp [longest]
  | cons b bs ih => rw [longest,Nat.max_le,List.forall_mem_cons,ih]

def pricesFor (bs : List Batch) (r a z : Nat) : List Curve :=
  let runs := group bs 0
  let p := repeated r a 0 z
  let t := build p (longest runs)
  runs.map fun b => curve p t b.size

def evaluate (c : Nat) : List Curve → Amount
  | [] => some 0
  | u::us => plus (chargeAt u c) (evaluate c us)

theorem removed (r a c z : Nat) :
    dropLong (repeated r a c z) = repeated r a 0 z := by
  funext i
  simp only [dropLong,repeated]
  by_cases eq : i = 18 <;> simp [eq]

theorem response {r a c z n m : Nat} (ok : n ≤ m) (cap : n ≤ 318)
    (t : Table) (cert : Table.Valid t (repeated r a 0 z) 0 m) :
    chargeAt (curve (repeated r a 0 z) t n) c =
      (piece (repeated r a c z) none 0 n).map Quote.price := by
  have clear : Table.Valid t (dropLong (repeated r a c z)) 0 m := by rwa [removed]
  have eq := same_price clear ok cap
  rw [removed] at eq
  exact eq

theorem evaluate_eq {bs : List Batch} (bound : Bound bs) (r a c z : Nat) :
    evaluate c (pricesFor bs r a z) = zeros bs r a c z := by
  let ms := group bs 0
  let p := repeated r a 0 z
  let t := build p (longest ms)
  have cert : Table.Valid t p 0 (longest ms) := valid (by rfl) _
  have largest := (size_range ms _).mp (Nat.le_refl _)
  have all (xs : List Batch) (sub : xs ⊆ ms) :
      evaluate c (xs.map (fun b => curve p t b.size)) = total (repeated r a c z) xs := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      have inList := sub List.mem_cons_self
      obtain ⟨there,same⟩ := List.mem_filter.mp inList
      have word : b.value = 0 := beq_iff_eq.mp same
      have top := response (c := c) (r := r) (a := a) (z := z) (largest _ inList) (bound b there) t cert
      rw [List.map_cons,evaluate,ih (fun _ mem => sub (List.mem_cons_of_mem _ mem)),total_cons]
      rw [rate,one,word]
      exact congrArg (fun x => plus x _) top
  exact all ms (List.Subset.refl _)

abbrev Grid := Array (Array (List Curve))

def prepare (bs : List Batch) (r : Nat) : Grid :=
  Array.ofFn fun a : Fin 8 => Array.ofFn fun z : Fin 8 => pricesFor bs r a.val z.val

def lookup (grid : Grid) (a c z : Nat) :=
  evaluate c (((grid[a]?).getD #[])[z]?.getD [])

theorem lookup_eq {bs : List Batch} (bound : Bound bs) (r a c z : Nat)
    (small : a < 8) (last : z < 8) :
    lookup (prepare bs r) a c z = zeros bs r a c z := by
  simp [lookup,prepare,small,last,evaluate_eq bound]

theorem fits {b : Books} (counts : CountsOK b) : Bound (batches (input b)) := by
  intro t mem
  have total := total_widths counts
  rw [← batch_size] at total
  obtain ⟨before,after,split⟩ := List.mem_iff_append.mp mem
  rw [split,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at total
  omega

end RCompress.Deflate.Describe.Zeros
