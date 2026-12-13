import RCompress.Algorithms.RunSeries
import RCompress.Spec.HeaderColumns

namespace RCompress.Brotli.Run
open PrefixCode
open Deflate.Describe.Joint (Amount Tariff fees plus plus_comm plus_left_comm plus_assoc plus_some
  plus_zero plus_zero_right)

def piecePrice (p : Prices) (b : Piece) : Amount :=
  let r := rates p b.value
  let mode := best (radix (tag b.value)) b.size (minimum b.before b.value) r
  mode.map fun k => r.pay (directCount b.before b.value b.size k) k

def total (p : Prices) : List Piece → Amount
  | [] => some 0
  | b::bs => plus (piecePrice p b) (total p bs)

def Good (bs : List Piece) := ∀ b ∈ bs, 0 < b.size ∧ b.value ≤ 15

variable {b : Piece} {bs : List Piece} {v w : Nat} {p q : Prices} {ws : List Nat}

theorem pieces_good (v : Nat) (ws : List Nat) (fit : ∀ i ∈ ws, i ≤ 15) :
    Good (pieces v ws) := by
  cases ws with
  | nil => simp [pieces,Good]
  | cons w ws =>
    obtain ⟨small,rest⟩ := List.forall_mem_cons.mp fit
    rw [pieces]
    exact List.forall_mem_cons.mpr ⟨⟨Nat.zero_lt_succ _,small⟩,
      pieces_good _ _ (fun _ h => rest _ (List.mem_of_mem_drop h))⟩
termination_by ws.length
decreasing_by subst_vars;simp;omega

theorem piece_bill (pos : 0 < b.size) (p : Prices) :
    piecePrice p b = (pick p b.before b.value b.size).map (charge p) := by
  unfold piecePrice pick
  dsimp only
  cases eq : best (radix (tag b.value)) b.size (minimum b.before b.value) (rates p b.value) with
  | none => rfl
  | some k =>
    have low : minimum b.before b.value ≤ b.size := by unfold minimum;split <;> omega
    simpa only [Option.map_some] using congrArg some
      (program_price pos (legal (radix_ok _).1 low eq).1 p).symm

theorem total_bill (ok : Good bs) (p : Prices) :
    total p bs = (spell p bs).map (charge p) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp ok
    rw [total,piece_bill h.1,ih t,spell]
    cases pick p b.before b.value b.size <;> cases spell p bs <;> simp [plus,charge]

def group (bs : List Piece) (w : Nat) := bs.filter (fun b => b.value == w)

def selected (p : Prices) (ws : List Nat) (bs : List Piece) :=
  total p (bs.filter fun b => ws.contains b.value)

theorem partition (p : Prices) (bs : List Piece) (unique : w ∉ ws) :
    selected p (w::ws) bs = plus (total p (group bs w)) (selected p ws bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases same : b.value = w
    · simp [selected,group,same,unique,total,plus_assoc] at ih ⊢
      rw [ih]
    · by_cases present : b.value ∈ ws
      · simp [selected,group,same,present,total] at ih ⊢
        rw [ih,plus_left_comm]
      · simp [selected,group,same,present] at ih ⊢
        exact ih

theorem samePrice (direct : p w = q w) (repeatEq : p (tag w) = q (tag w)) (bs : List Piece) :
    total p (group bs w) = total q (group bs w) := by
  have eq : rates p w = rates q w := by simp [rates,amount,direct,repeatEq]
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases same : b.value = w
    · simp [group,total,piecePrice,same,eq] at ih ⊢
      rw [ih]
    · simpa [group,same] using ih

end RCompress.Brotli.Run
