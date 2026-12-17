import RCompress.Formats.Brotli.Snapshots.Order.PartialSize
import RCompress.Formats.Brotli.Snapshots.Pages.CombinedEndpoints

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

structure Policy where
  rates : Zeta.Rates
  hint : Nat
  cap : Nat

def defaultPolicy : Policy := ⟨Zeta.units,1,131072⟩

def allowed (n u length : Nat) :=
  0 < u ∧ n ≤ 16 ∧ 5*Page.amount (8*u) length ≤ 2^24

instance (n u l : Nat) : Decidable (allowed n u l) := by unfold allowed;infer_instance

@[noinline] def orderFor (v : Policy) (n u : Nat) (xs : List Nat) : Option Result :=
  if allowed n u xs.length then
    some ((family u xs).search v.rates v.hint v.cap n u)
  else none

variable {n u : Nat} {xs : List Nat} {v : Policy} {result : Result}

theorem rejected (v : Policy) (n u : Nat) (xs : List Nat) :
    orderFor v n u xs = none ↔ ¬ allowed n u xs.length := by simp [orderFor]

theorem fits (pos : 0 < u) (small : n ≤ 16) {len : Nat} (short : len ≤ 32768) :
    allowed n u len := by
  have low : Page.amount (8*u) len ≤ 4096 := (Page.minimal (by omega : 0 < 8*u)).mpr (by omega)
  exact ⟨pos,small,by omega⟩

theorem sound (ok : xs ⊆ List.range n) (got : orderFor v n u xs = some result) :
    0 < u ∧ (family u xs).Winner n u result.order := by
  rw [orderFor] at got
  split at got
  next yes =>
    cases got
    obtain ⟨pos,small,bound⟩ := yes
    have room : (family u xs).Room := by rw [Family.fits,portions];omega
    exact ⟨pos,Family.optimum _ _ _ (valid pos ok) room small (short u xs)⟩
  next => contradiction

theorem minimum (ok : xs ⊆ List.range n) (got : orderFor v n u xs = some result)
    (other : List Nat) (competitor : other.Perm (List.range n)) :
    Page.Ends.quote u (rank result.order xs) ≤ Page.Ends.quote u (rank other xs) := by
  obtain ⟨pos,_,win⟩ := sound ok got
  simp only [Page.Ends.quote,ite_eq_right (Nat.ne_of_gt pos),bill pos]
  exact win other competitor

theorem encoded (ok : xs ⊆ List.range n) (got : orderFor v n u xs = some result)
    (other : List Nat) (competitor : other.Perm (List.range n)) :
    (Page.Ends.build u (rank result.order xs)).bytes ≤
      (Page.Ends.build u (rank other xs)).bytes := by
  obtain ⟨pos,_,win⟩ := sound ok got
  rw [physical pos,physical pos]
  exact win other competitor

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
