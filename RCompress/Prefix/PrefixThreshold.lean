import RCompress.Prefix.Counters

/-!
In the longer-first canonical order, the first k-bit integer assigned
to a leaf is the number of still-open k-bit prefixes. A code ends
exactly when the observed rank crosses this moving threshold.
-/
namespace RCompress.PrefixCode.Threshold
open Wire

def openAt (ws : List Nat) := base .longerFirst ws
def rank (bs : Bits) (k : Nat) := value (bs.take k).reverse
def pending (ws : List Nat) (bs : Bits) (k : Nat) := rank bs k < openAt ws k
instance (ws : List Nat) (bs : Bits) (k : Nat) : Decidable (pending ws bs k) := by
  unfold pending
  infer_instance

variable {ws : List Nat} {bs : Bits} {k d r : Nat}

theorem find_rank (less : r < ws.count k) :
    ∃ i, ws[i]? = some k ∧ (ws.take i).count k = r := by
  induction ws generalizing r with
  | nil => simp at less
  | cons x xs ih =>
    rw [List.count_cons] at less
    by_cases eq : x = k
    · subst x
      cases r with
      | zero => exact ⟨0,rfl,by simp⟩
      | succ r =>
        obtain ⟨i,hit,n⟩ := ih (r := r) (by simpa using less)
        exact ⟨i+1,hit,by simp [n]⟩
    · obtain ⟨i,hit,n⟩ := ih (r := r) (by simpa [eq] using less)
      exact ⟨i+1,hit,by simp [n,eq]⟩

theorem children (ok : Fits ws d) (le : k+1 ≤ d) :
    openAt ws (k+1) + ws.count (k+1) = 2*openAt ws k := by
  have hi := ok.level le
  simp only [openAt,base,used,Nat.pow_succ] at hi ⊢
  omega

theorem rank_spec (le : k ≤ bs.length) : Prefix k (rank bs k) (bs.take k) :=
  ⟨by simp [le],rfl⟩

theorem rank_step (le : k+1 ≤ bs.length) :
    2*rank bs k ≤ rank bs (k+1) ∧ rank bs (k+1) < 2*rank bs k+2 := by
  have pair := prefix_range (rank_spec (bs := bs) (k := k) (by omega))
    (rank_spec le) (List.take_prefix_take_left (by omega))
  simp only [Nat.add_sub_cancel_left,Nat.pow_one] at pair
  omega

theorem backwards (ok : Fits ws d) (le : k+1 ≤ d) (room : k+1 ≤ bs.length)
    (yes : pending ws bs (k+1)) : pending ws bs k := by
  have := children ok le
  have := rank_step room
  unfold pending at *
  omega

theorem crossed (ok : Fits ws d) (le : k+1 ≤ d) (room : k+1 ≤ bs.length) :
    pending ws bs k ∧ ¬ pending ws bs (k+1) ↔
      ∃ i, Shape .longerFirst ws i (bs.take (k+1)) := by
  have eq := children ok le
  have step := rank_step room
  unfold pending
  constructor
  · rintro ⟨a,b⟩
    have lt : rank bs (k+1) - openAt ws (k+1) < ws.count (k+1) := by omega
    obtain ⟨i,hit,n⟩ := find_rank lt
    refine ⟨i,k+1,⟨hit,by omega⟩,?_⟩
    have e : numeral .longerFirst ws i (k+1) = rank bs (k+1) := by
      change openAt ws (k+1) + _ = _
      omega
    rw [e]
    exact rank_spec room
  · rintro ⟨i,w,p,code⟩
    have len : k+1 = w := by simpa [room] using code.1
    subst w
    have := p.rank_lt
    have e : rank bs (k+1) = openAt ws (k+1) + (ws.take i).count (k+1) := code.2
    omega

end RCompress.PrefixCode.Threshold
