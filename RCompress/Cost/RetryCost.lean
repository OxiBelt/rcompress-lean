import RCompress.Cost.HeaderCharge

namespace RCompress.Brotli.Micro.Split
open Wire

variable {k w q : Nat} {prev : Option (Client k)} {f : Bytes → Option Bytes}

def price (w q : Nat) (prev : Option (Client k)) (xs : Bytes) :=
  match prev with
  | none => 0
  | some state => charge q state.out (dispatch w state.mode xs)

def total (w q : Nat) (prev : Option (Client k)) : List Bytes → Nat
  | [] => 0
  | xs::parts => price w q prev xs + total w q (receive w q prev xs) parts

theorem spend (ok : Valid w f prev) (xs : Bytes) (q : Nat) :
    price w q prev xs + credit (receive w q prev xs) ≤ credit prev + 8*xs.length := by
  cases prev with
  | none => exact Nat.zero_le _
  | some state =>
    exact Nat.le_trans (localPrice w q state.out (dispatch w state.mode xs)) (supplied ok xs)

theorem account (pos : 0 < q) (room : 24 ≤ w) (ok : Valid w f prev) (parts : List Bytes) :
    total w q prev parts + credit (parts.foldl (receive w q) prev) ≤
      credit prev + 8*parts.flatten.length := by
  induction parts generalizing prev f with
  | nil => simp [total]
  | cons xs parts ih =>
    have later := ih (validPacket pos room ok xs)
    have current := spend ok xs q
    rw [total,List.foldl_cons,List.flatten_cons,List.length_append];omega

/-- The transitions back into a coding header collectively resubmit
    at most the bit length of the entire input, including failed files. -/
theorem once (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat)
    (pos : 0 < q) (room : 24 ≤ w) (parts : List Bytes) :
    total w q (some ⟨#[],initial ctx src ext k⟩) parts ≤ 8*parts.flatten.length := by
  have cost := account pos room (initialized ctx src ext k w) parts
  have zero : credit (some ⟨#[],initial ctx src ext k⟩) = 0 := rfl
  rw [zero,Nat.zero_add] at cost
  exact Nat.le_trans (Nat.le_add_right _ _) cost

end RCompress.Brotli.Micro.Split
