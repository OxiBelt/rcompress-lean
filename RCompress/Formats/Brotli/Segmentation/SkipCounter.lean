import RCompress.Formats.Brotli.Transforms

namespace RCompress.Brotli.Segment

/-- Each trace symbol is the number of *following* bytes requested
    by its octet if the current position is a unit boundary. -/
def width : Rewrite → Nat
  | .ferment => 3
  | .shift _ => 4

def request (op : Rewrite) (x : UInt8) := op.unit x-1
def trace (op : Rewrite) (xs : Bytes) := xs.map (request op)
def Accepts (d : Nat) (xs : List Nat) := ∀ x ∈ xs, x < d

def step (q a : Nat) := if q = 0 then a else q-1
def run (q : Nat) (xs : List Nat) := xs.foldl step q

@[simp] theorem run_nil (q : Nat) : run q [] = q := rfl
@[simp] theorem run_cons (q x : Nat) (xs : List Nat) :
    run q (x::xs) = run (step q x) xs := rfl

theorem append (q : Nat) (xs ys : List Nat) :
    run q (xs++ys) = run (run q xs) ys := List.foldl_append

theorem skip {q : Nat} {xs : List Nat} (le : xs.length ≤ q) : run q xs = q-xs.length := by
  induction xs generalizing q with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons] at le
    rw [run_cons,step,ite_eq_right (by omega),ih (by omega),List.length_cons]
    omega

theorem stays {d q : Nat} {xs : List Nat} (ok : Accepts d xs) (start : q < d) :
    run q xs < d := by
  induction xs generalizing q with
  | nil => exact start
  | cons x xs ih =>
    obtain ⟨one,more⟩ := List.forall_mem_cons.mp ok
    exact ih more (by unfold step;split <;> omega)

theorem sizes (op : Rewrite) (x : UInt8) :
    1 ≤ op.unit x ∧ op.unit x ≤ width op ∧ width op ≤ 4 ∧ 3 ≤ width op := by
  cases op <;> simp only [Rewrite.unit,width] <;> repeat' first | split | omega

theorem valid (op : Rewrite) (xs : Bytes) : Accepts (width op) (trace op xs) := by
  intro a h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  have := sizes op x
  unfold request
  omega

def leader (n : Nat) : UInt8 :=
  if n = 0 then 65 else if n = 1 then 192 else if n = 2 then 224 else 240

theorem inverse (op : Rewrite) {n : Nat} (h : n < width op) : request op (leader n) = n := by
  cases op <;> simp only [width] at h
  all_goals
    have all : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases all with rfl|rfl|rfl|rfl <;> first | contradiction | rfl

theorem instantiate (op : Rewrite) {xs : List Nat} (h : Accepts (width op) xs) :
    trace op (xs.map leader) = xs := by
  rw [trace,List.map_map]
  exact (List.map_congr_left (g := id) (fun i mem => inverse op (h i mem))).trans
    (List.map_id xs)

end RCompress.Brotli.Segment
