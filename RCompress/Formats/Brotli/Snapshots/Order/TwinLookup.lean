import RCompress.Formats.Brotli.Snapshots.Order.GroupInterval

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

/-- Read two covering intervals at one scale. Equal widths need only one load. -/
def twin (get : Nat → Nat) (w u j : Nat) :=
  let left := get j
  if u = w then left else left ||| get (j+(u-w))

def Window (w u : Nat) := w ≤ u ∧ u < 2*w

theorem dyadic {u : Nat} (pos : 0 < u) : Window (2^u.log2) u := by
  rw [Window,Nat.mul_comm,←Nat.pow_succ]
  exact ⟨Nat.log2_self_le (by omega),Nat.lt_log2_self⟩

theorem union {w u : Nat} (scale : Window w u) (xs : List Nat) (j : Nat) :
    twin (fun i => span xs i w) w u j = span xs j u := by
  rw [twin]
  split
  next eq => rw [eq]
  next =>
    obtain ⟨lo,hi⟩ := scale
    rw [hit xs j (by omega : u-w ≤ w),Nat.sub_add_cancel lo]

theorem pageQuery {w u : Nat} (scale : Window w u) (xs : List Nat) (i : Nat) :
    twin (fun j => span xs j w) w u (u*i) = key (Page.chunk xs.toArray (8*u) i) := by
  rw [union scale,page]

theorem move {w u : Nat} (h : Window w u) :
    Window (if u+1 = 2*w then 2*w else w) (u+1) := by
  unfold Window at *
  split <;> omega

theorem monotoneWidth {w u : Nat} (h : Window w u) :
    0 < w ∧ u-w ≤ w := by unfold Window at h;omega

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
